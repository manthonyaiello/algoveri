with Ac_Automata;
package Candidate_State is
   Candidate : Ac_Automata.Results.Sequence := Ac_Automata.Results.Empty_Sequence;
   --  Candidate occurrence list returned by the tested function.
end Candidate_State;
--  Share the case output with the contract-only search body.

with Candidate_State;
with Judge_IO;
package body Ac_Automata is
   function Ac_Automata_Search
     (Haystack : Byte_Vectors.Vector; Patterns : Pattern_Vectors.Vector)
      return Results.Sequence is
   begin
      Judge_IO.Entered := True;
      return Candidate_State.Candidate;
   end Ac_Automata_Search;
   --  Return the case output through the unchanged soundness contract.

   procedure Lemma_Complete
     (Haystack : Byte_Vectors.Vector; Patterns : Pattern_Vectors.Vector;
      Pid, I : Big_Integer) is
   begin
      null;
   end Lemma_Complete;
   --  Let the unchanged lemma contract judge one matching occurrence.
end Ac_Automata;

with Ada.Command_Line;
with Ada.Exceptions;
with Ada.Text_IO;
with Ac_Automata; use Ac_Automata;
with Candidate_State;
with Judge_IO;
with SPARK.Big_Integers; use SPARK.Big_Integers;
procedure Judge is
   function Read_Bytes return Byte_Vectors.Vector;
   --  Decode a byte vector from explicit elements or compact repetition.

   function Read_Bytes return Byte_Vectors.Vector is
      Marker : constant String := Ada.Text_IO.Get_Line;
      --  Sequence encoding mode.
      Count : constant Natural := Natural'Value (Ada.Text_IO.Get_Line);
      --  Decoded sequence length.
      Value : U8 := 0;
      --  Byte shared by a repeated sequence.
      V : Byte_Vectors.Vector;
      --  Materialized input vector.
   begin
      if Marker = "R" then
         Value := U8'Value (Ada.Text_IO.Get_Line);
         return Byte_Vectors.To_Vector (Value, Byte_Vectors.Capacity_Range (Count));
      elsif Marker /= "N" then
         raise Constraint_Error;
      end if;
      for I in 1 .. Count loop
         if Marker = "N" then
            Value := U8'Value (Ada.Text_IO.Get_Line);
         end if;
         Byte_Vectors.Append (V, Value);
      end loop;
      return V;
   end Read_Bytes;

   function Read_Patterns return Pattern_Vectors.Vector;
   --  Decode and materialize each pattern, including repeated empty patterns.

   function Read_Patterns return Pattern_Vectors.Vector is
      Marker : constant String := Ada.Text_IO.Get_Line;
      --  Pattern sequence encoding mode.
      Count : constant Natural := Natural'Value (Ada.Text_IO.Get_Line);
      --  Number of patterns.
      Value : Byte_Vectors.Vector;
      --  Current or repeated pattern.
      V : Pattern_Vectors.Vector;
      --  Materialized pattern vector.
   begin
      if Marker = "R" then
         Value := Read_Bytes;
         return Pattern_Vectors.To_Vector (Value, Pattern_Vectors.Capacity_Range (Count));
      elsif Marker /= "N" then
         raise Constraint_Error;
      end if;
      for I in 1 .. Count loop
         if Marker = "N" then
            Value := Read_Bytes;
         end if;
         Pattern_Vectors.Append (V, Value);
      end loop;
      return V;
   end Read_Patterns;

   procedure Check_Complete
     (Haystack : Byte_Vectors.Vector; Patterns : Pattern_Vectors.Vector)
     with Ghost;
   --  Instantiate the original lemma at every occurrence in its finite domain.

   procedure Check_Complete
     (Haystack : Byte_Vectors.Vector; Patterns : Pattern_Vectors.Vector) is
   begin
      for P in 1 .. Pattern_Vectors.Last_Index (Patterns) loop
         for I in 0 .. Byte_Vectors.Last_Index (Haystack) loop
            if Matches_At
              (Haystack, Pattern_Vectors.Element (Patterns, P), To_Big_Integer (I))
            then
               Lemma_Complete
                 (Haystack, Patterns, To_Big_Integer (P - 1), To_Big_Integer (I));
            end if;
         end loop;
      end loop;
   end Check_Complete;

   Control : constant Boolean := Ada.Command_Line.Argument_Count > 0
     and then Ada.Command_Line.Argument (1) = "control";
   --  Select soundness alone as the weakened contract.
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
               Haystack : constant Byte_Vectors.Vector := Read_Bytes;
               --  Text to search.
               Patterns : constant Pattern_Vectors.Vector := Read_Patterns;
               --  Input patterns in their original order.
               Count : constant Natural := Natural'Value (Ada.Text_IO.Get_Line);
               --  Candidate occurrence count.
            begin
               Candidate_State.Candidate := Results.Empty_Sequence;
               for K in 1 .. Count loop
                  declare
                     Pid : constant Usize := Usize'Value (Ada.Text_IO.Get_Line);
                     --  Candidate pattern identifier.
                     Idx : constant Usize := Usize'Value (Ada.Text_IO.Get_Line);
                     --  Candidate text offset.
                  begin
                     Candidate_State.Candidate := Results.Add
                       (Candidate_State.Candidate, Match'(Pid => Pid, Idx => Idx));
                  end;
               end loop;
               begin
                  declare
                     Observed : constant Results.Sequence := Ac_Automata_Search (Haystack, Patterns);
                     --  Search output checked by the original function Post.
                     pragma Unreferenced (Observed);
                  begin
                     if not Control then
                        Check_Complete (Haystack, Patterns);
                     end if;
                  end;
                  Ada.Text_IO.Put_Line ("VERDICT " & Id & " true true");
               exception
                  when E : others =>
                     Ada.Text_IO.Put_Line
                       ("VERDICT " & Id & " " & Judge_IO.Failure (E, "ac_automata.ads"));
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
--  Judge candidate occurrences against original soundness and completeness contracts.
