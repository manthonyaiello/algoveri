with House_Robber;
package Candidate_State is
   --  Supply the candidate amount and its finite-search witness.
   Candidate : House_Robber.U64 := 0;
   --  Candidate returned by Rob.
   Witness : House_Robber.Int_Seqs.Sequence := House_Robber.Int_Seqs.Empty_Sequence
     with Ghost;
   --  Matching robbery plan, or the empty plan when search finds none.
end Candidate_State;

with Candidate_State;
with Judge_IO;
package body House_Robber is
   function Rob (Nums : Vectors.Vector) return U64 is
   begin
      Judge_IO.Entered := True;
      return Candidate_State.Candidate;
   end Rob;
   --  Return the case's candidate amount under the original precondition.

   function Witness_Houses (Nums : Vectors.Vector) return Int_Seqs.Sequence is
   begin
      return Candidate_State.Witness;
   end Witness_Houses;
   --  Return the enumerated candidate witness under the original postcondition.

   procedure Lemma_Upper_Bound
     (Nums : Vectors.Vector; Houses : Int_Seqs.Sequence) is
   begin
      null;
   end Lemma_Upper_Bound;
   --  Execute the original optimality contract for the supplied plan.
end House_Robber;

with Ada.Command_Line;
with Ada.Exceptions;
with Ada.Text_IO;
with House_Robber; use House_Robber;
with SPARK.Big_Integers; use SPARK.Big_Integers;
with Candidate_State;
with Judge_IO;
with Certificate_Judge;
procedure Judge is
   Control : constant Boolean := Ada.Command_Line.Argument_Count > 0
     and then Ada.Command_Line.Argument (1) = "control";
   --  Whether the upper-bound control is selected.

   procedure Check_Plans
     (Nums : Vectors.Vector; Houses : Int_Seqs.Sequence; Next : Natural)
     with Ghost;
   --  Check every increasing nonadjacent extension of the current plan.

   procedure Check_Plans
     (Nums : Vectors.Vector; Houses : Int_Seqs.Sequence; Next : Natural) is
   begin
      Lemma_Upper_Bound (Nums, Houses);
      if Total_Loot (Houses, Seq_U64_To_Int (Nums)) =
        Value_Numbers.To_Big_Integer (Candidate_State.Candidate)
      then
         Candidate_State.Witness := Houses;
      end if;
      if Next < Vectors.Last_Index (Nums) then
         for I in Next .. Vectors.Last_Index (Nums) - 1 loop
            Check_Plans
              (Nums, Int_Seqs.Add (Houses, To_Big_Integer (I)), I + 2);
         end loop;
      end if;
   end Check_Plans;
begin
   Ada.Text_IO.Put_Line
     ("BOUNDS U64 " & U64'Image (U64'First) & " " & U64'Image (U64'Last));
   if not Ada.Text_IO.End_Of_File then
      declare
         Id : constant String := Ada.Text_IO.Get_Line;
         --  Stable case identifier.
         Mode : constant String := Ada.Text_IO.Get_Line;
         --  Scalar comparison or supplied-certificate control target.
         --  Stable case identifier.
      begin
         if Mode /= "scalar" then
            Certificate_Judge (Id, Mode, Control);
         else
         Judge_IO.Entered := False;
         begin
            declare
               Given : constant U64 := U64'Value (Ada.Text_IO.Get_Line);
               --  Candidate maximum loot.
               Size : constant Natural := Natural'Value (Ada.Text_IO.Get_Line);
               --  Number of input house values.
               Nums : Vectors.Vector;
               --  One-based storage for the input values.
            begin
               for I in 1 .. Size loop
                  Vectors.Append (Nums, U64'Value (Ada.Text_IO.Get_Line));
               end loop;
               Candidate_State.Candidate := Given;
               begin
                  declare
                     Result : constant U64 := Rob (Nums);
                     --  Execute the original input contract before enumerating plans.
                  begin
                     Candidate_State.Witness := Int_Seqs.Empty_Sequence;
                     Check_Plans (Nums, Int_Seqs.Empty_Sequence, 0);
                     if not Control then
                        declare
                           Witness : constant Int_Seqs.Sequence := Witness_Houses (Nums)
                             with Ghost;
                           --  Execute the original attainability contract.
                        begin
                           pragma Assert (Int_Seqs.Length (Witness) >= 0);
                        end;
                     end if;
                     Ada.Text_IO.Put_Line ("VERDICT " & Id & " true true");
                  end;
               exception
                  when E : others =>
                     Ada.Text_IO.Put_Line
                       ("VERDICT " & Id & " " & Judge_IO.Failure (E, "house_robber.ads"));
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
--  Judge both original optimality clauses or the weakened upper-bound control.

with Ada.Exceptions;
with Ada.Text_IO;
with SPARK.Big_Integers; use SPARK.Big_Integers;
with House_Robber; use House_Robber;
with Candidate_State;
with Judge_IO;
procedure Certificate_Judge (Id, Target : String; Control : Boolean) is

   Kind : constant String := Ada.Text_IO.Get_Line;
   --  Witness attainment or competitor-bound comparison.
   Candidate : constant U64 := U64'Value (Ada.Text_IO.Get_Line);
   --  Supplied scalar amount.
   Size : constant Natural := Natural'Value (Ada.Text_IO.Get_Line);
   --  Number of houses.
   Nums : Vectors.Vector;
   --  Supplied house values.
   Cert : Int_Seqs.Sequence with Ghost;
   --  Supplied house indices.
   Result : U64;
   --  Scalar checked by the original input contract.
   procedure Weak_Certificate
     with Ghost, Post => (for all I in Cert => Int_Seqs.Get (Cert, I) >= 0) and then (Target =
       "house_robber.bounds" or else (for all I in Cert => Int_Seqs.Get (Cert, I) < To_Big_Integer
       (Vectors.Last_Index (Nums)))) and then (Target = "house_robber.separation" or else (for all I in
       Cert => (if I < Int_Seqs.Length (Cert) then Int_Seqs.Get (Cert, I + 1) >= Int_Seqs.Get (Cert, I) +
       2))) and then (if Kind = "lemma" then (Target = "house_robber.upper_bound" or else Total_Loot
       (Cert, Seq_U64_To_Int (Nums)) <= Value_Numbers.To_Big_Integer (Candidate)) else (Target =
       "house_robber.attainment" or else Total_Loot (Cert, Seq_U64_To_Int (Nums)) =
       Value_Numbers.To_Big_Integer (Candidate)));
   --  Retain every certificate conjunct except the selected weakening.
   procedure Weak_Certificate is
   begin
      null;
   end Weak_Certificate;
   --  Execute the selected weakened certificate contract.

begin
   Judge_IO.Entered := False;
   for I in 1 .. Size loop
      Vectors.Append (Nums, U64'Value (Ada.Text_IO.Get_Line));
   end loop;
   declare
      Count : constant Natural := Natural'Value (Ada.Text_IO.Get_Line);
      --  Number of supplied house indices.
   begin
      for I in 1 .. Count loop
         Cert := Int_Seqs.Add (Cert, From_String (Ada.Text_IO.Get_Line));
      end loop;
   end;
   Candidate_State.Candidate := Candidate;
   Candidate_State.Witness := Cert;
   Result := Rob (Nums);
   if Control then
      Weak_Certificate;
   else
      if Kind = "lemma" then
         Lemma_Upper_Bound (Nums, Cert);
      else
         declare
            Checked : constant Int_Seqs.Sequence := Witness_Houses (Nums) with Ghost;
            --  Supplied plan checked by the original witness contract.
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
          (E, (if Control then "certificate_judge.adb" else "house_robber.ads")));
end Certificate_Judge;
--  Judge the supplied witness separately from the scalar existential.
--  @param Id Stable identifier for the supplied certificate.
--  @param Target Conjunct selected for the control weakening.
--  @param Control True selects the independently weakened certificate contract.
