with Longest_Increasing_Subsequence;
package Candidate_State is
   Candidate : Longest_Increasing_Subsequence.U64 := 0;
   --  Length returned by the judge-side LIS body.
   Witness : Longest_Increasing_Subsequence.Indices.Sequence with Ghost;
   --  Enumerated candidate witness supplied to the original ghost function.
end Candidate_State;
--  Share the candidate length and its finite witness with the tested bodies.

with Candidate_State;
with Judge_IO;
package body Longest_Increasing_Subsequence is
   function LIS (Seq : Vectors.Sequence) return U64 is
   begin
      Judge_IO.Entered := True;
      return Candidate_State.Candidate;
   end LIS;
   --  Return the case's candidate length for contract evaluation.

   function Witness_Indices (Seq : Vectors.Sequence) return Indices.Sequence is
   begin
      return Candidate_State.Witness;
   end Witness_Indices;
   --  Return the enumerated candidate for the original attainment contract.

   procedure Lemma_Upper_Bound
     (Seq : Vectors.Sequence; Sub : Indices.Sequence) is
   begin
      null;
   end Lemma_Upper_Bound;
   --  Evaluate the original upper-bound postcondition for the supplied subsequence.
end Longest_Increasing_Subsequence;

with Ada.Command_Line;
with Ada.Exceptions;
with Ada.Text_IO;
with SPARK.Big_Integers; use SPARK.Big_Integers;
with Longest_Increasing_Subsequence; use Longest_Increasing_Subsequence;
with Candidate_State;
with Judge_IO;
with Certificate_Judge;
procedure Judge is
   use type I32, U64, Index;

   function Weak_Witness (Seq : Vectors.Sequence) return Indices.Sequence
     with Ghost,
       Pre => Positions.To_Big_Integer (Vectors.Last (Seq))
         <= 16#7FFF_FFFF_FFFF_FFFF#,
       Post => Is_Valid_IS (Seq, Weak_Witness'Result);
   --  Check witness validity with an unrestricted witness length.

   function Weak_Witness (Seq : Vectors.Sequence) return Indices.Sequence is
   begin
      return Candidate_State.Witness;
   end Weak_Witness;

   procedure Enumerate
     (Seq : Vectors.Sequence; Next : Index; Sub : Indices.Sequence;
      Check_Upper : Boolean) with Ghost;
   --  Visit every increasing index subset, selecting a witness or checking its bound.

   procedure Enumerate
     (Seq : Vectors.Sequence; Next : Index; Sub : Indices.Sequence;
      Check_Upper : Boolean) is
   begin
      if Is_Valid_IS (Seq, Sub) then
         if Check_Upper then
            if Indices.Length (Sub) > 0 then
               Lemma_Upper_Bound (Seq, Sub);
            end if;
         elsif Indices.Length (Sub) = Results.To_Big_Integer (Candidate_State.Candidate) then
            Candidate_State.Witness := Sub;
         end if;
      end if;
      for I in Next .. Vectors.Last (Seq) - 1 loop
         Enumerate (Seq, I + 1,
           Indices.Add (Sub, Positions.To_Big_Integer (I)), Check_Upper);
      end loop;
   end Enumerate;

   Control : constant Boolean := Ada.Command_Line.Argument_Count > 0
     and then Ada.Command_Line.Argument (1) = "control";
   --  Whether to check the weakened witness contract.
begin
   Ada.Text_IO.Put_Line
     ("BOUNDS I32 " & I32'Image (I32'First) & " " & I32'Image (I32'Last)
      & " Index " & Index'Image (Index'First) & " " & Index'Image (Index'Last)
      & " U64 " & U64'Image (U64'First) & " " & U64'Image (U64'Last));
   if not Ada.Text_IO.End_Of_File then
      declare
         Id : constant String := Ada.Text_IO.Get_Line;
         --  Stable case identifier.
         Mode : constant String := Ada.Text_IO.Get_Line;
         --  Scalar comparison or supplied-certificate control target.
         --  Stable identifier of this framed case.
      begin
         if Mode /= "scalar" then
            Certificate_Judge (Id, Mode, Control);
         else
         Judge_IO.Entered := False;
         begin
            declare
               Count : constant Index := Index'Value (Ada.Text_IO.Get_Line);
               --  Number of input elements to decode.
               Seq : Vectors.Sequence;
               --  Input vector with one-based storage positions.
            begin
               for I in 1 .. Count loop
                  Seq := Vectors.Add (Seq, I32'Value (Ada.Text_IO.Get_Line));
               end loop;
               Candidate_State.Candidate := U64'Value (Ada.Text_IO.Get_Line);
               begin
                  declare
                     Observed : constant U64 := LIS (Seq);
                     --  Candidate returned after evaluating the original LIS precondition.
                  begin
                     Candidate_State.Witness := Indices.Empty_Sequence;
                     Enumerate (Seq, 0, Indices.Empty_Sequence, False);
                     declare
                        Witness : constant Indices.Sequence :=
                          (if Control then Weak_Witness (Seq) else Witness_Indices (Seq))
                          with Ghost;
                        --  Evaluate the original or weakened witness postcondition.
                     begin
                        Enumerate (Seq, 0, Indices.Empty_Sequence, True);
                     end;
                  end;
                  Ada.Text_IO.Put_Line ("VERDICT " & Id & " true true");
               exception
                  when E : others =>
                     Ada.Text_IO.Put_Line
                       ("VERDICT " & Id & " " & Judge_IO.Failure
                          (E, "longest_increasing_subsequence.ads"));
               end;
            end;
         exception
            when E : others =>
               Ada.Text_IO.Put_Line ("VERDICT " & Id & " error "
                 & Ada.Exceptions.Exception_Name (E));
         end;
         end if;
      end;
   end if;
end Judge;
--  Decide the Skolem-form contracts by exhaustive increasing index subsets.

with Ada.Exceptions;
with Ada.Text_IO;
with SPARK.Big_Integers; use SPARK.Big_Integers;
with Longest_Increasing_Subsequence; use Longest_Increasing_Subsequence;
with Candidate_State;
with Judge_IO;
procedure Certificate_Judge (Id, Target : String; Control : Boolean) is
   use type I32, Index;

   Kind : constant String := Ada.Text_IO.Get_Line;
   --  Witness attainment or competitor-bound comparison.
   Candidate : constant U64 := U64'Value (Ada.Text_IO.Get_Line);
   --  Supplied subsequence length.
   Size : constant Natural := Natural'Value (Ada.Text_IO.Get_Line);
   --  Number of input elements.
   Seq : Vectors.Sequence;
   --  Original input elements.
   Cert : Indices.Sequence with Ghost;
   --  Supplied zero-based positions.
   Result : U64;
   --  Scalar checked by the original input contract.
   function Value_At (I : Big_Integer) return I32 is
     (Vectors.Get (Seq, Positions.From_Big_Integer (I) + 1))
     with Ghost, Pre => I >= 0
       and then I < Positions.To_Big_Integer (Vectors.Last (Seq));
   --  Read a selected input value within the original lookup domain.
   procedure Weak_Certificate
     with Ghost, Post => (for all I in Cert => Indices.Get (Cert, I) >= 0) and then (for all I in Cert =>
       Indices.Get (Cert, I) < Positions.To_Big_Integer (Vectors.Last (Seq))) and then (Target =
       "longest_increasing_subsequence.index_order" or else (for all I in Cert => (for all J in Cert =>
       (if I < J then Indices.Get (Cert, I) < Indices.Get (Cert, J))))) and then (Target =
       "longest_increasing_subsequence.value_order" or else (for all I in Cert => (for all J in Cert =>
       (if I < J then Value_At (Indices.Get (Cert, I)) < Value_At (Indices.Get (Cert, J)))))) and then
       (if Kind = "lemma" then (Target = "longest_increasing_subsequence.upper_bound" or else
       Indices.Length (Cert) <= Results.To_Big_Integer (Candidate)) else (Target =
       "longest_increasing_subsequence.attainment" or else Indices.Length (Cert) = Results.To_Big_Integer
       (Candidate)));
   --  Retain every certificate conjunct except the selected weakening.
   procedure Weak_Certificate is
   begin
      null;
   end Weak_Certificate;
   --  Execute the selected weakened certificate contract.

begin
   Judge_IO.Entered := False;
   for I in 1 .. Size loop
      Seq := Vectors.Add (Seq, I32'Value (Ada.Text_IO.Get_Line));
   end loop;
   declare
      Count : constant Natural := Natural'Value (Ada.Text_IO.Get_Line);
      --  Number of supplied positions.
   begin
      for I in 1 .. Count loop
         Cert := Indices.Add (Cert, From_String (Ada.Text_IO.Get_Line));
      end loop;
   end;
   Candidate_State.Candidate := Candidate;
   Candidate_State.Witness := Cert;
   Result := LIS (Seq);
   if Control then
      Weak_Certificate;
   else
      if Kind = "lemma" then
         Lemma_Upper_Bound (Seq, Cert);
      else
         declare
            Checked : constant Indices.Sequence := Witness_Indices (Seq) with Ghost;
            --  Supplied positions checked by the original witness contract.
         begin
            null;
         end;
      end if;
   end if;
   Ada.Text_IO.Put_Line ("VERDICT " & Id & " true true");
exception
   when E : others =>
      Ada.Text_IO.Put_Line
        ("VERDICT " & Id & " " & Judge_IO.Failure
          (E, (if Control then "certificate_judge.adb" else "longest_increasing_subsequence.ads")));
end Certificate_Judge;
--  Judge the supplied witness separately from the scalar existential.
--  @param Id Stable identifier for the supplied certificate.
--  @param Target Conjunct selected for the control weakening.
--  @param Control True selects the independently weakened certificate contract.
