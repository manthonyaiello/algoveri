with String_Search_Naive;
package Candidate_State is
   Candidate : String_Search_Naive.Offsets.Vector;
   --  Candidate offsets returned by the contract judge body.
end Candidate_State;
--  Share the constructed offset candidate with the tested function.

with Candidate_State;
with Judge_IO;
package body String_Search_Naive is
   function Naive_Search (Haystack, Needle : Bytes.Vector) return Offsets.Vector is
   begin
      Judge_IO.Entered := True;
      return Candidate_State.Candidate;
   end Naive_Search;
   --  Return the candidate offsets under the original contract.
end String_Search_Naive;

with Ada.Command_Line;
with Ada.Exceptions;
with Ada.Text_IO;
with String_Search_Naive; use String_Search_Naive;
with Candidate_State;
with Judge_IO;
procedure Judge is
   function Read_Bytes return Bytes.Vector;
   --  Decode an explicit vector or a repeated byte at a length boundary.

   function Read_Bytes return Bytes.Vector is
      Mode : constant String := Ada.Text_IO.Get_Line;
      --  Repeated or explicit encoding marker.
      Size : constant Natural := Natural'Value (Ada.Text_IO.Get_Line);
      --  Number of stored bytes.
      Result : Bytes.Vector;
      --  Decoded one-based byte vector.
   begin
      if Mode = "R" then
         declare
            Value : constant Byte := Byte'Value (Ada.Text_IO.Get_Line);
            --  Repeated byte value.
         begin
            for I in 1 .. Size loop
               Bytes.Append (Result, Value);
            end loop;
         end;
      elsif Mode = "V" then
         for I in 1 .. Size loop
            Bytes.Append (Result, Byte'Value (Ada.Text_IO.Get_Line));
         end loop;
      else
         raise Constraint_Error;
      end if;
      return Result;
   end Read_Bytes;

   function Weak (Haystack, Needle : Bytes.Vector) return Offsets.Vector
     with Pre => Bytes.Last_Index (Haystack) < 1_000_000
       and then Bytes.Last_Index (Needle) < 1_000_000,
       Post =>
         (for all K in 1 .. Offsets.Last_Index (Weak'Result) =>
            Matches_At (Haystack, Needle, Offsets.Element (Weak'Result, K)));
   --  Return candidate offsets under the soundness-only contract and input bounds.

   function Weak (Haystack, Needle : Bytes.Vector) return Offsets.Vector is
   begin
      Judge_IO.Entered := True;
      return Candidate_State.Candidate;
   end Weak;
   --  Supply the candidate offsets to the weakened contract.

   Control : constant Boolean := Ada.Command_Line.Argument_Count > 0
     and then Ada.Command_Line.Argument (1) = "control";
   --  Whether this action judges the weakened contract.
begin
   Ada.Text_IO.Put_Line
     ("BOUNDS Byte " & Byte'Image (Byte'First) & " " & Byte'Image (Byte'Last)
      & " Usize " & Usize'Image (Usize'First) & " " & Usize'Image (Usize'Last));
   if not Ada.Text_IO.End_Of_File then
      declare
         Id : constant String := Ada.Text_IO.Get_Line;
         --  Stable case identifier.
      begin
         Judge_IO.Entered := False;
         begin
            declare
               Size : constant Natural := Natural'Value (Ada.Text_IO.Get_Line);
               --  Number of candidate offsets.
               Haystack, Needle : Bytes.Vector;
               --  Actual input vectors passed to the original contract.
               Result : Offsets.Vector;
               --  Offsets returned by the selected judge body.
            begin
               Offsets.Clear (Candidate_State.Candidate);
               for I in 1 .. Size loop
                  Offsets.Append
                    (Candidate_State.Candidate, Usize'Value (Ada.Text_IO.Get_Line));
               end loop;
               Haystack := Read_Bytes;
               Needle := Read_Bytes;
               begin
                  if Control then
                     Result := Weak (Haystack, Needle);
                  else
                     Result := Naive_Search (Haystack, Needle);
                  end if;
                  Ada.Text_IO.Put_Line ("VERDICT " & Id & " true true");
               exception
                  when E : others =>
                     Ada.Text_IO.Put_Line
                       ("VERDICT " & Id & " " & Judge_IO.Failure
                          (E, (if Control then "judge.adb" else "string_search_naive.ads")));
               end;
            end;
         exception
            when E : others =>
               Ada.Text_IO.Put_Line ("VERDICT " & Id & " error "
                 & Ada.Exceptions.Exception_Name (E));
         end;
      end;
   end if;
end Judge;
--  Judge byte-search pairs against the original or weakened contract.
