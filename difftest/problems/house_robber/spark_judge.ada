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
procedure Judge is
   Control : constant Boolean := Ada.Command_Line.Argument_Count > 0
     and then Ada.Command_Line.Argument (1) = "control";
   --  Whether attainability is omitted from the contract checks.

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
      begin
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
      end;
   end if;
end Judge;
--  Judge both original optimality clauses or the weakened upper-bound control.
