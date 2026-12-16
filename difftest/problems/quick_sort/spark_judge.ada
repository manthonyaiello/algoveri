with Quick_Sort;
package Candidate_State is
   Candidate : Quick_Sort.Vectors.Vector;
   --  Candidate vector returned by the tested function.
   Certificate : Quick_Sort.Permutations.Sequence;
   --  Occurrence-matching permutation certificate for the candidate.
end Candidate_State;
--  Share the candidate and its index certificate with contract bodies.

with Candidate_State;
with Judge_IO;
package body Quick_Sort is
   function Sort (V : Vectors.Vector) return Vectors.Vector is
   begin
      Judge_IO.Entered := True;
      return Candidate_State.Candidate;
   end Sort;
   --  Return the supplied output for the original sorting contract.

   function Witness_Permutation (V : Vectors.Vector) return Permutations.Sequence is
   begin
      Judge_IO.Entered := True;
      return Candidate_State.Certificate;
   end Witness_Permutation;
   --  Return the supplied certificate for the original permutation contract.
end Quick_Sort;

with Ada.Command_Line;
with Ada.Exceptions;
with Ada.Text_IO;
with Quick_Sort; use Quick_Sort;
with Candidate_State;
with Judge_IO;
with SPARK.Big_Integers; use SPARK.Big_Integers;
procedure Judge is
   use type Int32;

   function Read_Vector return Vectors.Vector;
   --  Decode a length-prefixed vector of signed machine integers.

   function Read_Vector return Vectors.Vector is
      Size : constant Natural := Natural'Value (Ada.Text_IO.Get_Line);
      --  Number of following elements.
      Result : Vectors.Vector;
      --  Decoded one-based vector.
   begin
      for I in 1 .. Size loop
         Vectors.Append (Result, Int32'Value (Ada.Text_IO.Get_Line));
      end loop;
      return Result;
   end Read_Vector;

   function Weak (V : Vectors.Vector) return Vectors.Vector
     with Post => Is_Sorted (Weak'Result)
       and then Vectors.Last_Index (Weak'Result) = Vectors.Last_Index (V);
   --  Judge sortedness and length with unrestricted element multiplicities.

   function Weak (V : Vectors.Vector) return Vectors.Vector is
   begin
      Judge_IO.Entered := True;
      return Candidate_State.Candidate;
   end Weak;

   function Weak_Positions (V : Vectors.Vector; Omit : String) return Vectors.Vector
     with Post => Is_Sorted (Weak_Positions'Result)
       and then Vectors.Last_Index (Weak_Positions'Result) = Vectors.Last_Index (V)
       and then Permutations.Length (Candidate_State.Certificate)
         = To_Big_Integer (Vectors.Last_Index (V))
       and then (for all I in 1 .. Vectors.Last_Index (V) =>
         Permutations.Get (Candidate_State.Certificate, To_Big_Integer (I)) >= 0
         and then Permutations.Get (Candidate_State.Certificate, To_Big_Integer (I))
           < To_Big_Integer (Vectors.Last_Index (V)) + 0)
       and then (Omit = "quick_sort.distinctness" or else
         (for all I in 1 .. Vectors.Last_Index (V) =>
           (for all J in I .. Vectors.Last_Index (V) =>
             (if I < J then Permutations.Get (Candidate_State.Certificate, To_Big_Integer (I))
               /= Permutations.Get (Candidate_State.Certificate, To_Big_Integer (J))))))
       and then (Omit = "quick_sort.element_match" or else
         (for all I in 1 .. Vectors.Last_Index (V) =>
           Vectors.Element (Weak_Positions'Result, I) = Vectors.Element (V,
             To_Integer (Permutations.Get (Candidate_State.Certificate, To_Big_Integer (I))) + 1)));
   --  Retain ordering, length and every positional clause except the named target.
   --  @param V Original values whose multiplicities are preserved.
   --  @param Omit Positional conjunct selected for the control.
   --  @return The supplied candidate vector.

   function Weak_Positions (V : Vectors.Vector; Omit : String) return Vectors.Vector is
   begin
      Judge_IO.Entered := True;
      return Candidate_State.Candidate;
   end Weak_Positions;
   --  Return the candidate through the single-conjunct weakening.

   Control : constant Boolean := Ada.Command_Line.Argument_Count > 0
     and then Ada.Command_Line.Argument (1) = "control";
   --  Whether this action judges the weakened contract.
begin
   Ada.Text_IO.Put_Line
     ("BOUNDS Int32 " & Int32'Image (Int32'First) & " " & Int32'Image (Int32'Last));
   if not Ada.Text_IO.End_Of_File then
      declare
         Id : constant String := Ada.Text_IO.Get_Line;
         --  Stable case identifier.
      begin
         Judge_IO.Entered := False;
         begin
            declare
               Mode : constant String := Ada.Text_IO.Get_Line;
               --  Scalar comparison or named positional control.
               V : constant Vectors.Vector := Read_Vector;
               --  Original input values.
            begin
               Candidate_State.Candidate := Read_Vector;
               for I in 1 .. Vectors.Last_Index (Candidate_State.Candidate) loop
                  Candidate_State.Certificate := Permutations.Add
                    (Candidate_State.Certificate, From_String (Ada.Text_IO.Get_Line));
               end loop;
               begin
                  declare
                     Result : constant Vectors.Vector := (if Control and then Mode /= "scalar" then Weak_Positions (V, Mode)
                        elsif Control then Weak (V) else Sort (V));
                     --  Candidate assessed by the sorting contract.
                  begin
                     if not Control then
                        declare
                           P : constant Permutations.Sequence := Witness_Permutation (V)
                             with Ghost;
                           --  Certificate assessed by the permutation contract.
                        begin
                           null;
                        end;
                     end if;
                  end;
                  Ada.Text_IO.Put_Line ("VERDICT " & Id & " true true");
               exception
                  when E : others =>
                     Ada.Text_IO.Put_Line
                       ("VERDICT " & Id & " " & Judge_IO.Failure
                          (E, (if Control then "judge.adb" else "quick_sort.ads")));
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
--  Execute the sorting and permutation contracts for one framed list candidate.
