with Insertion_Sort;
package Candidate_State is
   --  Share the candidate vector with the contract bodies.
   Supplied : Boolean := False;
   --  Whether the case provides a positional certificate.
   Certificate : Insertion_Sort.Permutations.Sequence;
   --  Supplied source positions for the original permutation contract.
   Candidate : Insertion_Sort.Vectors.Vector;
   --  Candidate returned by Sort and checked by the certificate contract.
end Candidate_State;

with Candidate_State;
with Judge_IO;
package body Insertion_Sort is
   function Sort (V : Vectors.Vector) return Vectors.Vector is
   begin
      Judge_IO.Entered := True;
      return Candidate_State.Candidate;
   end Sort;
   --  Return the case's candidate for the original ordering and length checks.

   function Witness_Permutation (V : Vectors.Vector) return Permutations.Sequence is
      Used : array (1 .. Vectors.Last_Index (V)) of Boolean := (others => False);
      --  Source positions already assigned to a candidate element.
      P : Permutations.Sequence := Permutations.Empty_Sequence;
      --  Certificate assembled in candidate order.
      Match : Natural;
      --  Unused matching position, or zero when the candidate has an extra value.
   begin
      if Candidate_State.Supplied then
         return Candidate_State.Certificate;
      end if;
      for I in 1 .. Vectors.Last_Index (Candidate_State.Candidate) loop
         Match := 0;
         for J in 1 .. Vectors.Last_Index (V) loop
            if not Used (J) and then
              Vectors.Element (V, J) = Vectors.Element (Candidate_State.Candidate, I)
            then
               Match := J;
               Used (J) := True;
               exit;
            end if;
         end loop;
         P := Permutations.Add (P, To_Big_Integer (Match));
      end loop;
      return P;
   end Witness_Permutation;
   --  Match each candidate occurrence to an unused source position.
end Insertion_Sort;

with Ada.Command_Line;
with Ada.Exceptions;
with Ada.Text_IO;
with SPARK.Big_Integers; use SPARK.Big_Integers;
with Insertion_Sort; use Insertion_Sort;
with Candidate_State;
with Judge_IO;
procedure Judge is
   use type I32;

   function Read_Vector return Vectors.Vector;
   --  Read a length-prefixed list into one-based vector storage.

   function Read_Vector return Vectors.Vector is
      Size : constant Natural := Natural'Value (Ada.Text_IO.Get_Line);
      --  Number of elements in this vector.
      V : Vectors.Vector;
      --  Decoded elements in their original order.
   begin
      for I in 1 .. Size loop
         Vectors.Append (V, I32'Value (Ada.Text_IO.Get_Line));
      end loop;
      return V;
   end Read_Vector;

   function Weak (V : Vectors.Vector) return Vectors.Vector
     with Post => Is_Sorted (Weak'Result)
       and then Vectors.Last_Index (Weak'Result) = Vectors.Last_Index (V);
   --  Judge ordering and length with unrestricted element multiplicities.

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
         Permutations.Get (Candidate_State.Certificate, To_Big_Integer (I)) >= 1
         and then Permutations.Get (Candidate_State.Certificate, To_Big_Integer (I))
           < To_Big_Integer (Vectors.Last_Index (V)) + 1)
       and then (Omit = "insertion_sort.distinctness" or else
         (for all I in 1 .. Vectors.Last_Index (V) =>
           (for all J in I .. Vectors.Last_Index (V) =>
             (if I < J then Permutations.Get (Candidate_State.Certificate, To_Big_Integer (I))
               /= Permutations.Get (Candidate_State.Certificate, To_Big_Integer (J))))))
       and then (Omit = "insertion_sort.element_match" or else
         (for all I in 1 .. Vectors.Last_Index (V) =>
           Vectors.Element (Weak_Positions'Result, I) = Vectors.Element (V,
             To_Integer (Permutations.Get (Candidate_State.Certificate, To_Big_Integer (I))) )));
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
   --  Whether this invocation checks the weakened contract.
begin
   Ada.Text_IO.Put_Line
     ("BOUNDS I32 " & I32'Image (I32'First) & " " & I32'Image (I32'Last)
      & " Natural " & Natural'Image (Natural'First) & " " & Natural'Image (Natural'Last));
   if not Ada.Text_IO.End_Of_File then
      declare
         Id : constant String := Ada.Text_IO.Get_Line;
         --  Stable identifier for the candidate pair.
      begin
         Judge_IO.Entered := False;
         begin
            declare
               Mode : constant String := Ada.Text_IO.Get_Line;
               --  Scalar comparison or named positional control.
               V : constant Vectors.Vector := Read_Vector;
               --  Original input vector.
               Result : Vectors.Vector;
               --  Output returned by the candidate body.
               Certificate : Permutations.Sequence with Ghost;
               --  Certificate whose original postcondition checks permutation.
            begin
               Candidate_State.Candidate := Read_Vector;
               Candidate_State.Supplied := Mode /= "scalar";
               if Candidate_State.Supplied then
                  for I in 1 .. Vectors.Last_Index (Candidate_State.Candidate) loop
                     Candidate_State.Certificate := Permutations.Add
                       (Candidate_State.Certificate, From_String (Ada.Text_IO.Get_Line));
                  end loop;
               end if;
               begin
                  if Control and then Mode /= "scalar" then
                     Result := Weak_Positions (V, Mode);
                  elsif Control then
                     Result := Weak (V);
                  else
                     Result := Sort (V);
                     Certificate := Witness_Permutation (V);
                  end if;
                  Ada.Text_IO.Put_Line ("VERDICT " & Id & " true true");
               exception
                  when E : others =>
                     Ada.Text_IO.Put_Line
                       ("VERDICT " & Id & " " & Judge_IO.Failure
                          (E, (if Control then "judge.adb" else "insertion_sort.ads")));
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
--  Judge both original sorting contracts or the weakened ordering contract.
