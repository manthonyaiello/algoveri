with Merge_Sort;
package Candidate_State is
   Candidate : Merge_Sort.Vectors.Vector;
   --  Candidate output supplied to the sorting contract.
   Positions : Merge_Sort.Permutations.Sequence with Ghost;
   --  One-based source positions supplied to the witness contract.
end Candidate_State;
--  Share the candidate vector and certificate with the tested functions.

with Candidate_State;
with Judge_IO;
package body Merge_Sort is
   function Sort (V : Vectors.Vector) return Vectors.Vector is
   begin
      Judge_IO.Entered := True;
      return Candidate_State.Candidate;
   end Sort;
   --  Return the candidate through the original sorting contract.

   function Witness_Permutation (V : Vectors.Vector) return Permutations.Sequence is
   begin
      return Candidate_State.Positions;
   end Witness_Permutation;
   --  Return the supplied certificate through the original witness contract.
end Merge_Sort;

with Ada.Command_Line;
with Ada.Exceptions;
with Ada.Text_IO;
with SPARK.Big_Integers; use SPARK.Big_Integers;
with Merge_Sort; use Merge_Sort;
with Candidate_State;
with Judge_IO;
procedure Judge is
   use type I32;

   function Read_Vector return Vectors.Vector;
   --  Read a length-framed vector of signed machine integers.

   function Read_Vector return Vectors.Vector is
      Size : constant Natural := Natural'Value (Ada.Text_IO.Get_Line);
      --  Number of elements in the frame.
      Result : Vectors.Vector;
      --  One-based vector assembled from the frame.
   begin
      for I in 1 .. Size loop
         Vectors.Append (Result, I32'Value (Ada.Text_IO.Get_Line));
      end loop;
      return Result;
   end Read_Vector;

   function Read_Positions return Permutations.Sequence with Ghost;
   --  Read a length-framed sequence of mathematical source indices.

   function Read_Positions return Permutations.Sequence is
      Size : constant Natural := Natural'Value (Ada.Text_IO.Get_Line);
      --  Number of indices in the certificate.
      Result : Permutations.Sequence := Permutations.Empty_Sequence;
      --  Certificate assembled in candidate order.
   begin
      for I in 1 .. Size loop
         Result := Permutations.Add (Result, From_String (Ada.Text_IO.Get_Line));
      end loop;
      return Result;
   end Read_Positions;

   function Weak (V : Vectors.Vector) return Vectors.Vector
     with Post => Is_Sorted (Weak'Result)
       and then Vectors.Last_Index (Weak'Result) = Vectors.Last_Index (V)
       and then Permutations.Length (Candidate_State.Positions)
         = To_Big_Integer (Vectors.Last_Index (V))
       and then
         (for all I in 1 .. Vectors.Last_Index (V) =>
            Permutations.Get (Candidate_State.Positions, To_Big_Integer (I)) >= 1
            and then Permutations.Get (Candidate_State.Positions, To_Big_Integer (I))
              <= To_Big_Integer (Vectors.Last_Index (V)));
   --  Judge order, lengths and index bounds with unrestricted distinctness and element matching.

   function Weak (V : Vectors.Vector) return Vectors.Vector is
   begin
      Judge_IO.Entered := True;
      return Candidate_State.Candidate;
   end Weak;

   function Weak_Named (V : Vectors.Vector; Target : String) return Vectors.Vector
     with Post => Is_Sorted (Weak_Named'Result)
       and then Vectors.Last_Index (Weak_Named'Result) = Vectors.Last_Index (V)
       and then Permutations.Length (Candidate_State.Positions)
         = To_Big_Integer (Vectors.Last_Index (V))
       and then
         (for all I in 1 .. Vectors.Last_Index (V) =>
            Permutations.Get (Candidate_State.Positions, To_Big_Integer (I)) >= 1
            and then Permutations.Get (Candidate_State.Positions, To_Big_Integer (I))
              <= To_Big_Integer (Vectors.Last_Index (V)))
       and then
         (Target = "merge_sort.distinct" or else
            (for all I in 1 .. Vectors.Last_Index (V) =>
               (for all J in I .. Vectors.Last_Index (V) =>
                  (if I /= J then
                     Permutations.Get (Candidate_State.Positions, To_Big_Integer (I))
                       /= Permutations.Get (Candidate_State.Positions, To_Big_Integer (J))))))
       and then
         (Target = "merge_sort.element_match" or else
            (for all I in 1 .. Vectors.Last_Index (V) =>
               Vectors.Element (Weak_Named'Result, I) = Vectors.Element
                 (V, To_Integer
                   (Permutations.Get (Candidate_State.Positions, To_Big_Integer (I))))));
   --  Judge a supplied certificate while omitting its single named conjunct.
   --  @param V Original input vector.
   --  @param Target Distinctness or element correspondence selected for weakening.
   --  @return Candidate vector checked by the retained certificate clauses.

   function Weak_Named (V : Vectors.Vector; Target : String) return Vectors.Vector is
   begin
      Judge_IO.Entered := True;
      return Candidate_State.Candidate;
   end Weak_Named;
   --  Return the candidate through the selected named control contract.

   Control : constant Boolean := Ada.Command_Line.Argument_Count > 0
     and then Ada.Command_Line.Argument (1) = "control";
   --  Whether this action uses the weakened contract.
begin
   Ada.Text_IO.Put_Line
     ("BOUNDS I32 " & I32'Image (I32'First) & " " & I32'Image (I32'Last)
      & " Natural " & Natural'Image (Natural'First) & " " & Natural'Image (Natural'Last));
   if not Ada.Text_IO.End_Of_File then
      declare
         Id : constant String := Ada.Text_IO.Get_Line;
         --  Stable case identifier.
         Mode : constant String := Ada.Text_IO.Get_Line;
         --  Existing scalar comparison or named certificate control.
      begin
         Judge_IO.Entered := False;
         begin
            declare
               V : constant Vectors.Vector := Read_Vector;
               --  Original input vector.
            begin
               Candidate_State.Candidate := Read_Vector;
               Candidate_State.Positions := Read_Positions;
               begin
                  declare
                     Result : constant Vectors.Vector :=
                       (if Control and then Mode /= "scalar" then Weak_Named (V, Mode)
                        elsif Control then Weak (V) else Sort (V));
                     --  Output assessed by the selected sorting contract.
                  begin
                     if not Control then
                        declare
                           Positions : constant Permutations.Sequence :=
                             Witness_Permutation (V) with Ghost;
                           --  Certificate assessed by the original witness contract.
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
                          (E, (if Control then "judge.adb" else "merge_sort.ads")));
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
--  Judge sorting candidates with both original contracts or the weakened control.
