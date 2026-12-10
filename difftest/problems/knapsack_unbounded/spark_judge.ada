with Knapsack_Unbounded;
package Candidate_State is
   Candidate : Knapsack_Unbounded.U64 := 0;
   --  Candidate supplied by the case.
   Counts : Knapsack_Unbounded.Int_Seqs.Sequence with Ghost;
   --  Feasible counts selected for the attainment contract.
end Candidate_State;

with Candidate_State;
with Judge_IO;
package body Knapsack_Unbounded is
   function Solve_Knapsack_Unbounded
     (Weights, Values : Vectors.Sequence; Capacity : U64) return U64 is
   begin
      Judge_IO.Entered := True;
      return Candidate_State.Candidate;
   end Solve_Knapsack_Unbounded;
   --  Return the candidate through the unchanged input contract.

   function Witness_Counts
     (Weights, Values : Vectors.Sequence; Capacity : U64)
      return Int_Seqs.Sequence is
   begin
      return Candidate_State.Counts;
   end Witness_Counts;
   --  Return the counts selected by finite enumeration.

   procedure Lemma_Upper_Bound
     (Weights, Values : Vectors.Sequence; Capacity : U64;
      Counts : Int_Seqs.Sequence) is
   begin
      null;
   end Lemma_Upper_Bound;
   --  Let the original postcondition judge the supplied strategy.
end Knapsack_Unbounded;

with Ada.Command_Line;
with Ada.Exceptions;
with Ada.Text_IO;
with Knapsack_Unbounded; use Knapsack_Unbounded;
with SPARK.Big_Integers; use SPARK.Big_Integers;
with Candidate_State;
with Judge_IO;
procedure Judge is
   use type U64;
   use type Index;
   Control : constant Boolean := Ada.Command_Line.Argument_Count > 0
     and then Ada.Command_Line.Argument (1) = "control";
   --  Whether upper-bound calls are omitted.

   function Read_Vector return Vectors.Sequence is
      Size : constant Natural := Natural'Value (Ada.Text_IO.Get_Line);
      --  Number of serialized entries.
      Items : Vectors.Sequence;
      --  One-based original input representation.
   begin
      for I in 1 .. Size loop
         Items := Vectors.Add (Items, U64'Value (Ada.Text_IO.Get_Line));
      end loop;
      return Items;
   end Read_Vector;
   --  Decode a length-prefixed input vector.

   procedure Check (W, V : Vectors.Sequence; Cap : U64) with Ghost;
   --  Judge all feasible strategies and an attaining candidate witness.

   procedure Check (W, V : Vectors.Sequence; Cap : U64) is
      IW : constant Int_Seqs.Sequence := Seq_U64_To_Int (W);
      --  Mathematical input weights.
      IV : constant Int_Seqs.Sequence := Seq_U64_To_Int (V);
      --  Mathematical input values.
      Limit : constant Big_Integer := U64_Integers.To_Big_Integer (Cap);
      --  Capacity interpreted without machine arithmetic.
      Target : constant Big_Integer := U64_Integers.To_Big_Integer (Candidate_State.Candidate);
      --  Candidate interpreted without machine arithmetic.

      procedure Visit (Counts : Int_Seqs.Sequence; Left : Item_Count);
      --  Enumerate each count vector once and select an attaining vector.

      procedure Visit (Counts : Int_Seqs.Sequence; Left : Item_Count) is
      begin
         if Left = 0 then
            if Is_Valid_Strategy (Counts, IW, Limit) then
               if Total_Value (Counts, IV) = Target then
                  Candidate_State.Counts := Counts;
               end if;
               if not Control then
                  Lemma_Upper_Bound (W, V, Cap, Counts);
               end if;
            end if;
         else
            for C in U64 range 0 .. Cap loop
               Visit (Int_Seqs.Add (Counts, U64_Integers.To_Big_Integer (C)), Left - 1);
            end loop;
         end if;
      end Visit;

      Witness : Int_Seqs.Sequence;
      --  Result whose original postcondition checks attainment.
   begin
      Candidate_State.Counts := Int_Seqs.Empty_Sequence;
      for I in 1 .. Vectors.Last (W) loop
         Candidate_State.Counts := Int_Seqs.Add (Candidate_State.Counts, 0);
      end loop;
      Visit (Int_Seqs.Empty_Sequence, Vectors.Last (W));
      Witness := Witness_Counts (W, V, Cap);
   end Check;
begin
   Ada.Text_IO.Put_Line
     ("BOUNDS U64 " & U64'Image (U64'First) & " " & U64'Image (U64'Last));
   if not Ada.Text_IO.End_Of_File then
      declare
         Id : constant String := Ada.Text_IO.Get_Line;
         --  Stable case identifier.
      begin
         Judge_IO.Entered := False;
         begin
            Candidate_State.Candidate := U64'Value (Ada.Text_IO.Get_Line);
            declare
               Cap : constant U64 := U64'Value (Ada.Text_IO.Get_Line);
               --  Capacity supplied by the case.
               W : constant Vectors.Sequence := Read_Vector;
               --  Input weights.
               V : constant Vectors.Sequence := Read_Vector;
               --  Input values.
               Result : U64;
               --  Candidate returned through the original precondition.
            begin
               begin
                  Result := Solve_Knapsack_Unbounded (W, V, Cap);
                  Check (W, V, Cap);
                  Ada.Text_IO.Put_Line ("VERDICT " & Id & " true true");
               exception
                  when E : others =>
                     Ada.Text_IO.Put_Line
                       ("VERDICT " & Id & " " & Judge_IO.Failure (E, "knapsack_unbounded.ads"));
               end;
            end;
         exception
            when E : others =>
               Ada.Text_IO.Put_Line ("VERDICT " & Id & " error " & Ada.Exceptions.Exception_Name (E));
         end;
      end;
   end if;
end Judge;
--  Compare original contracts or the attainment-only control for one case.
