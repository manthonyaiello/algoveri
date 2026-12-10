with Kmp;
package Candidate_State is
   --  Supply the same candidate to soundness and completeness checks.
   Candidate : Kmp.Index_Vectors.Vector;
   --  Offsets returned by every call during this case.
end Candidate_State;

with Candidate_State;
with Judge_IO;
package body Kmp is
   function Kmp_Search
     (Haystack, Needle : Byte_Vectors.Vector) return Index_Vectors.Vector is
   begin
      Judge_IO.Entered := True;
      return Candidate_State.Candidate;
   end Kmp_Search;
   --  Return the candidate for the original soundness contract.

   procedure Lemma_Complete
     (Haystack, Needle : Byte_Vectors.Vector; I : Big_Integer) is
   begin
      null;
   end Lemma_Complete;
   --  Execute the original completeness postcondition at the supplied match.
end Kmp;

with Ada.Command_Line;
with Ada.Exceptions;
with Ada.Text_IO;
with SPARK.Big_Integers; use SPARK.Big_Integers;
with Kmp; use Kmp;
with Candidate_State;
with Judge_IO;
procedure Judge is
   function Read_Bytes return Byte_Vectors.Vector;
   --  Reconstruct explicit bytes or an exact repeated-byte array.

   function Read_Bytes return Byte_Vectors.Vector is
      Mode : constant String := Ada.Text_IO.Get_Line;
      --  Explicit-array or repeated-byte marker.
      Size : constant Natural := Natural'Value (Ada.Text_IO.Get_Line);
      --  Number of bytes to reconstruct.
      Result : Byte_Vectors.Vector;
      --  One-based byte vector.
   begin
      if Mode = "R" then
         declare
            Value : constant U8 := U8'Value (Ada.Text_IO.Get_Line);
            --  Byte repeated at each position.
         begin
            Byte_Vectors.Append (Result, Value, Byte_Vectors.Capacity_Range (Size));
         end;
      elsif Mode = "A" then
         for I in 1 .. Size loop
            Byte_Vectors.Append (Result, U8'Value (Ada.Text_IO.Get_Line));
         end loop;
      else
         raise Constraint_Error;
      end if;
      return Result;
   end Read_Bytes;

   procedure Check_Complete (Haystack, Needle : Byte_Vectors.Vector) with Ghost;
   --  Instantiate the original lemma for every possible matching offset.

   procedure Check_Complete (Haystack, Needle : Byte_Vectors.Vector) is
   begin
      if Byte_Vectors.Last_Index (Needle) <= Byte_Vectors.Last_Index (Haystack) then
         for I in 0 .. Byte_Vectors.Last_Index (Haystack) - Byte_Vectors.Last_Index (Needle) loop
            if Matches_At (Haystack, Needle, To_Big_Integer (I)) then
               Lemma_Complete (Haystack, Needle, To_Big_Integer (I));
            end if;
         end loop;
      end if;
   end Check_Complete;

   Control : constant Boolean := Ada.Command_Line.Argument_Count > 0
     and then Ada.Command_Line.Argument (1) = "control";
   --  Whether to execute the soundness-only weakened variant.
begin
   Ada.Text_IO.Put_Line
     ("BOUNDS Usize " & Usize'Image (Usize'First) & " " & Usize'Image (Usize'Last));
   if not Ada.Text_IO.End_Of_File then
      declare
         Id : constant String := Ada.Text_IO.Get_Line;
         --  Stable case identifier.
      begin
         Judge_IO.Entered := False;
         begin
            declare
               Count : constant Natural := Natural'Value (Ada.Text_IO.Get_Line);
               --  Number of candidate offsets.
            begin
               for K in 1 .. Count loop
                  Index_Vectors.Append
                    (Candidate_State.Candidate, Usize'Value (Ada.Text_IO.Get_Line));
               end loop;
               declare
                  Haystack : constant Byte_Vectors.Vector := Read_Bytes;
                  --  Text supplied to the original contract.
                  Needle : constant Byte_Vectors.Vector := Read_Bytes;
                  --  Pattern supplied to the original contract.
                  Result : Index_Vectors.Vector;
                  --  Candidate returned through the tested declaration.
               begin
                  begin
                     Result := Kmp_Search (Haystack, Needle);
                     if not Control then
                        Check_Complete (Haystack, Needle);
                     end if;
                     Ada.Text_IO.Put_Line ("VERDICT " & Id & " true true");
                  exception
                     when E : others =>
                        Ada.Text_IO.Put_Line
                          ("VERDICT " & Id & " " & Judge_IO.Failure (E, "kmp.ads"));
                  end;
               end;
            end;
         exception
            when E : others =>
               Ada.Text_IO.Put_Line
                 ("VERDICT " & Id & " error " & Ada.Exceptions.Exception_Name (E));
         end;
      end;
   end if;
end Judge;
--  Judge soundness and every finite instance of the original completeness lemma.
