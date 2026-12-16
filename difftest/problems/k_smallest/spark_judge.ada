with K_Smallest;
package Candidate_State is
   Candidate : K_Smallest.I32 := 0;
   --  Selected-value candidate returned by the judge body.
   Sorted : K_Smallest.Values.Sequence := K_Smallest.Values.Empty_Sequence;
   --  Sorted input supplied as an existential certificate.
   Permutation : K_Smallest.Indices.Sequence := K_Smallest.Indices.Empty_Sequence;
   --  Zero-based input positions certifying Sorted.
end Candidate_State;
--  Share the candidate and sorted certificates with the original function bodies.

with Candidate_State;
with Judge_IO;
package body K_Smallest is
   function Quick_Select (V : Values.Sequence; K : Usize) return Selection_Result is
   begin
      Judge_IO.Entered := True;
      return (V, Candidate_State.Candidate);
   end Quick_Select;
   --  Return the scalar candidate and preserve the input data.

   function Witness_Output_Permutation
     (V : Values.Sequence; K : Usize) return Indices.Sequence is
      P : Indices.Sequence := Indices.Empty_Sequence;
      --  Identity certificate for the unchanged output data.
      I : Big_Integer := 0;
      --  Next zero-based source position.
   begin
      while I < Values.Length (V) loop
         P := Indices.Add (P, I);
         I := I + 1;
      end loop;
      return P;
   end Witness_Output_Permutation;
   --  Certify the judge body's unchanged output data.

   function Witness_Sorted (V : Values.Sequence; K : Usize) return Values.Sequence is
   begin
      return Candidate_State.Sorted;
   end Witness_Sorted;
   --  Return the sorted certificate for the selected-value contract.

   function Witness_Sorted_Permutation
     (V : Values.Sequence; K : Usize) return Indices.Sequence is
   begin
      return Candidate_State.Permutation;
   end Witness_Sorted_Permutation;
   --  Return the input-index certificate for the sorted witness.
end K_Smallest;

with Ada.Command_Line;
with Ada.Exceptions;
with Ada.Text_IO;
with SPARK.Big_Integers; use SPARK.Big_Integers;
with K_Smallest; use K_Smallest;
with Candidate_State;
with Judge_IO;
procedure Judge is
   use type I32;

   function Weak_Permutation
     (V, S : Values.Sequence; P : Indices.Sequence; Omit : String) return Boolean is
     (Indices.Length (P) = Values.Length (V)
      and then (for all I in P => Indices.Get (P, I) >= 0
        and then Indices.Get (P, I) < Values.Length (V))
      and then (Omit = "k_smallest.distinctness" or else
        (for all I in P => (for all J in P =>
          (if I < J then Indices.Get (P, I) /= Indices.Get (P, J)))))
      and then Values.Length (V) = Values.Length (S)
      and then (Omit = "k_smallest.element_match" or else
        (for all I in S => Values.Get (S, I) = Values.Get (V, Indices.Get (P, I) + 1))))
     with Ghost;
   --  Check every permutation leaf except the selected positional conjunct.
   --  @param V Original input values.
   --  @param S Proposed sorted-list certificate.
   --  @param P Zero-based source positions.
   --  @param Omit Positional conjunct selected for the control.
   --  @return True when the retained permutation clauses hold.

   function Weak (V : Values.Sequence; K : Usize) return Selection_Result
     with Pre => Sizes.To_Big_Integer (K) < Values.Length (V),
       Post => Values.Length (Weak'Result.Data) = Values.Length (V)
         and then Is_Sorted (Candidate_State.Sorted)
         and then Is_Permutation (V, Candidate_State.Sorted, Candidate_State.Permutation);
   --  Judge a candidate using sorted permutation certificates and an unrestricted value.

   function Weak (V : Values.Sequence; K : Usize) return Selection_Result is
   begin
      Judge_IO.Entered := True;
      return (V, Candidate_State.Candidate);
   end Weak;

   function Weak_Certificate
     (V : Values.Sequence; K : Usize; Omit : String) return Values.Sequence
     with Ghost,
       Pre => Sizes.To_Big_Integer (K) < Values.Length (V),
       Post => Values.Length (Weak_Certificate'Result) = Values.Length (V)
         and then (Omit = "k_smallest.sorted" or else Is_Sorted (Weak_Certificate'Result))
         and then (Omit = "k_smallest.selected" or else Values.Get
           (Weak_Certificate'Result, Sizes.To_Big_Integer (K) + 1) = Candidate_State.Candidate)
         and then (Omit = "k_smallest.permutation" or else Weak_Permutation
           (V, Weak_Certificate'Result, Candidate_State.Permutation, Omit));
   --  Check the supplied certificate while omitting its named conjunct.
   --  @param V Original values whose permutation is required.
   --  @param K Zero-based selected position.
   --  @param Omit Conjunct selected for the control weakening.
   --  @return Supplied sorted-list certificate.

   function Weak_Certificate
     (V : Values.Sequence; K : Usize; Omit : String) return Values.Sequence is
   begin
      return Candidate_State.Sorted;
   end Weak_Certificate;
   --  Return the supplied certificate through the weakened contract.

   Control : constant Boolean := Ada.Command_Line.Argument_Count > 0
     and then Ada.Command_Line.Argument (1) = "control";
   --  Whether to judge the weakened selected-value contract.
begin
   Ada.Text_IO.Put_Line
     ("BOUNDS I32 " & I32'Image (I32'First) & " " & I32'Image (I32'Last)
      & " Usize " & Usize'Image (Usize'First) & " " & Usize'Image (Usize'Last));
   if not Ada.Text_IO.End_Of_File then
      declare
         Id : constant String := Ada.Text_IO.Get_Line;
         --  Stable identifier for this input and candidate.
      begin
         Judge_IO.Entered := False;
         begin
            declare
               Mode : constant String := Ada.Text_IO.Get_Line;
               --  Scalar mode or supplied-certificate control target.
               Given : constant I32 := I32'Value (Ada.Text_IO.Get_Line);
               --  Selected-value candidate.
               K : constant Usize := Usize'Value (Ada.Text_IO.Get_Line);
               --  Zero-based selection index.
               Size : constant Natural := Natural'Value (Ada.Text_IO.Get_Line);
               --  Length of the input.
               V : Values.Sequence := Values.Empty_Sequence;
               --  Original input sequence.
            begin
               for I in 1 .. Size loop
                  V := Values.Add (V, I32'Value (Ada.Text_IO.Get_Line));
               end loop;
               Candidate_State.Candidate := Given;
               declare
                  Sorted_Size : constant Natural := Natural'Value (Ada.Text_IO.Get_Line);
                  --  Number of supplied sorted-list values.
               begin
                  for I in 1 .. Sorted_Size loop
                     Candidate_State.Sorted := Values.Add
                       (Candidate_State.Sorted, I32'Value (Ada.Text_IO.Get_Line));
                  end loop;
               end;
               declare
                  Permutation_Size : constant Natural := Natural'Value (Ada.Text_IO.Get_Line);
                  --  Number of supplied source positions.
               begin
                  for I in 1 .. Permutation_Size loop
                     Candidate_State.Permutation := Indices.Add
                       (Candidate_State.Permutation, From_String (Ada.Text_IO.Get_Line));
                  end loop;
               end;
               begin
                  declare
                     Result : constant Selection_Result :=
                       (if Control and then Mode = "scalar" then Weak (V, K)
                        else Quick_Select (V, K));
                     --  Result whose original Data length contract has executed.
                     Output_P : constant Indices.Sequence :=
                       Witness_Output_Permutation (V, K) with Ghost;
                     --  Checked certificate for preservation of the output data.
                  begin
                     if Control and then Mode /= "scalar" then
                        declare
                           Sorted : constant Values.Sequence := Weak_Certificate (V, K, Mode)
                             with Ghost;
                           --  Supplied witness checked with one conjunct weakened.
                        begin
                           null;
                        end;
                     elsif not Control then
                        declare
                           Sorted : constant Values.Sequence := Witness_Sorted (V, K) with Ghost;
                           --  Checked sorted witness attaining the candidate at K.
                           Sorted_P : constant Indices.Sequence :=
                             Witness_Sorted_Permutation (V, K) with Ghost;
                           --  Checked permutation certificate for the sorted witness.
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
                          (E, (if Control then "judge.adb" else "k_smallest.ads")));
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
--  Judge selection candidates through the original contracts and their witnesses.
