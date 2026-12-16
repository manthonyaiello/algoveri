with Coin_Change;
package Candidate_State is
   Candidate : Coin_Change.I64 := 0;
   --  Candidate supplied to the original return-value function.
   Witness : Coin_Change.Int_Seqs.Sequence := Coin_Change.Int_Seqs.Empty_Sequence
     with Ghost;
   --  Enumerated exact-count witness supplied to its original contract.
end Candidate_State;

with Candidate_State;
with Judge_IO;
package body Coin_Change is
   function Min_Coins (Coins : Coin_Vectors.Vector; Amount : U64) return I64 is
   begin
      Judge_IO.Entered := True;
      return Candidate_State.Candidate;
   end Min_Coins;
   --  Return the case's candidate under the unchanged input contract.

   function Witness_Counts
     (Coins : Coin_Vectors.Vector; Amount : U64) return Int_Seqs.Sequence is
   begin
      return Candidate_State.Witness;
   end Witness_Counts;
   --  Return the selected vector under the unchanged attainment contract.

   procedure Lemma_Lower_Bound
     (Coins : Coin_Vectors.Vector; Amount : U64; Counts : Int_Seqs.Sequence) is
   begin
      null;
   end Lemma_Lower_Bound;
   --  Execute the original lower-bound and impossibility contract.
end Coin_Change;

with Ada.Command_Line;
with Ada.Exceptions;
with Ada.Strings.Fixed;
with Ada.Text_IO;
with Coin_Change; use Coin_Change;
with SPARK.Big_Integers; use SPARK.Big_Integers;
with Candidate_State;
with Judge_IO;
with Certificate_Judge;
procedure Judge is
   use type I64;
   Control : constant Boolean := Ada.Command_Line.Argument_Count > 0
     and then Ada.Command_Line.Argument (1) = "control";
   --  Whether the lower-bound clause is weakened.

   procedure Weak_Lower_Bound
     (Coins : Coin_Vectors.Vector; Amount : U64; Counts : Int_Seqs.Sequence)
     with Ghost,
       Pre => Is_Valid_Change
         (Counts, Seq_U64_To_Int (Coins), U64_Integers.To_Big_Integer (Amount)),
       Post => Min_Coins (Coins, Amount) /= -1;
   --  Retain impossibility while accepting nonminimal attained coin counts.

   procedure Weak_Lower_Bound
     (Coins : Coin_Vectors.Vector; Amount : U64; Counts : Int_Seqs.Sequence) is
   begin
      null;
   end Weak_Lower_Bound;

   procedure Check_Post (Coins : Coin_Vectors.Vector; Amount : U64)
     with Ghost;
   --  Execute the Skolem contracts over the complete bounded count population.

   procedure Check_Post (Coins : Coin_Vectors.Vector; Amount : U64) is
      procedure Visit (Index : Natural; Counts : Int_Seqs.Sequence)
        with Ghost;
      --  Enumerate the remaining count-vector coordinates.

      procedure Visit (Index : Natural; Counts : Int_Seqs.Sequence) is
      begin
         if Index > Coin_Vectors.Last_Index (Coins) then
            if Is_Valid_Change
              (Counts, Seq_U64_To_Int (Coins), U64_Integers.To_Big_Integer (Amount))
            then
               if Total_Coins (Counts) =
                 I64_Integers.To_Big_Integer (Candidate_State.Candidate)
               then
                  Candidate_State.Witness := Counts;
               end if;
               if Control then
                  Weak_Lower_Bound (Coins, Amount, Counts);
               else
                  Lemma_Lower_Bound (Coins, Amount, Counts);
               end if;
            end if;
         else
            for Value in U64 range 0 .. Amount loop
               Visit (Index + 1,
                 Int_Seqs.Add (Counts, U64_Integers.To_Big_Integer (Value)));
            end loop;
         end if;
      end Visit;
   begin
      Candidate_State.Witness := Int_Seqs.Empty_Sequence;
      Visit (1, Int_Seqs.Empty_Sequence);
      if Candidate_State.Candidate /= -1 then
         Candidate_State.Witness := Witness_Counts (Coins, Amount);
      end if;
   end Check_Post;
begin
   Ada.Text_IO.Put_Line
     ("BOUNDS U64 " & U64'Image (U64'First) & " " & U64'Image (U64'Last)
      & " I64 " & I64'Image (I64'First) & " " & I64'Image (I64'Last));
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
               Given : constant I64 := I64'Value (Ada.Text_IO.Get_Line);
               --  Candidate minimum number of coins.
               Amount : constant U64 := U64'Value (Ada.Text_IO.Get_Line);
               --  Monetary target.
               Size : constant Natural := Natural'Value (Ada.Text_IO.Get_Line);
               --  Number of denominations in the framed input.
               Coins : Coin_Vectors.Vector;
               --  One-based representation of the denomination list.
               Result : I64;
               --  Output of the original candidate-returning function.
            begin
               for I in 1 .. Size loop
                  Coin_Vectors.Append (Coins, U64'Value (Ada.Text_IO.Get_Line));
               end loop;
               Candidate_State.Candidate := Given;
               begin
                  Result := Min_Coins (Coins, Amount);
                  Check_Post (Coins, Amount);
                  Ada.Text_IO.Put_Line ("VERDICT " & Id & " true true");
               exception
                  when E : others =>
                     Ada.Text_IO.Put_Line
                       ("VERDICT " & Id & " " & Judge_IO.Failure
                          (E, (if Control and then Ada.Strings.Fixed.Index
                             (Ada.Exceptions.Exception_Message (E), "judge.adb:") > 0
                           then "judge.adb" else "coin_change.ads")));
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
--  Judge candidate counts through the original Skolemized SPARK contracts.

with Ada.Exceptions;
with Ada.Text_IO;
with SPARK.Big_Integers; use SPARK.Big_Integers;
with Coin_Change; use Coin_Change;
with Candidate_State;
with Judge_IO;
procedure Certificate_Judge (Id, Target : String; Control : Boolean) is
   use type I64;

   Kind : constant String := Ada.Text_IO.Get_Line;
   --  Witness attainment or competitor-bound comparison.
   Candidate : constant I64 := I64'Value (Ada.Text_IO.Get_Line);
   --  Scalar whose attainment or lower bound is checked.
   Amount : constant U64 := U64'Value (Ada.Text_IO.Get_Line);
   --  Monetary target.
   Size : constant Natural := Natural'Value (Ada.Text_IO.Get_Line);
   --  Number of denominations.
   Coins : Coin_Vectors.Vector;
   --  Supplied denominations.
   Cert : Int_Seqs.Sequence with Ghost;
   --  Supplied mathematical count vector.
   Result : I64;
   --  Result checked by the original input contract.
   procedure Weak_Certificate
     with Ghost, Post => (if Kind = "lemma" then Is_Valid_Change (Cert, Seq_U64_To_Int (Coins),
       U64_Integers.To_Big_Integer (Amount)) and then (Target = "coin_change.feasibility" or else
       Candidate /= -1) and then (Target = "coin_change.lower_bound" or else Total_Coins (Cert) >=
       I64_Integers.To_Big_Integer (Candidate)) else Int_Seqs.Length (Cert) = To_Big_Integer
       (Coin_Vectors.Last_Index (Coins)) and then (Target = "coin_change.nonnegative" or else (for all I
       in Cert => Int_Seqs.Get (Cert, I) >= 0)) and then (Target = "coin_change.amount" or else
       Total_Amount (Cert, Seq_U64_To_Int (Coins)) = U64_Integers.To_Big_Integer (Amount)) and then
       (Target = "coin_change.attainment" or else Total_Coins (Cert) = I64_Integers.To_Big_Integer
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
      Coin_Vectors.Append (Coins, U64'Value (Ada.Text_IO.Get_Line));
   end loop;
   declare
      Count : constant Natural := Natural'Value (Ada.Text_IO.Get_Line);
      --  Number of supplied counts.
   begin
      for I in 1 .. Count loop
         Cert := Int_Seqs.Add (Cert, From_String (Ada.Text_IO.Get_Line));
      end loop;
   end;
   Candidate_State.Candidate := Candidate;
   Candidate_State.Witness := Cert;
   Result := Min_Coins (Coins, Amount);
   if Control then
      Weak_Certificate;
   else
      if Kind = "lemma" then
         Lemma_Lower_Bound (Coins, Amount, Cert);
      else
         declare
            Checked : constant Int_Seqs.Sequence := Witness_Counts (Coins, Amount) with Ghost;
            --  Certificate checked by the original witness contract.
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
          (E, (if Control then "certificate_judge.adb" else "coin_change.ads")));
end Certificate_Judge;
--  Judge the supplied witness separately from the scalar existential.
--  @param Id Stable identifier for the supplied certificate.
--  @param Target Conjunct selected for the control weakening.
--  @param Control True selects the independently weakened certificate contract.
