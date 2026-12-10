with Gcd;
package Candidate_State is
   Candidate : Gcd.U64 := 0;
   --  Candidate returned by the contract judge body.
end Candidate_State;
--  Share the unsigned candidate with the original package body.

with Candidate_State;
with Judge_IO;
package body Gcd is
   function Compute_Gcd (A, B : U64) return U64 is
   begin
      Judge_IO.Entered := True;
      return Candidate_State.Candidate;
   end Compute_Gcd;
   --  Return the case's candidate for evaluation by the original contracts.

   function Witness_Factor
     (A, B : U64; First : Boolean) return Big_Integer is
   begin
      return (if Candidate_State.Candidate = 0 then 0
              else Numbers.To_Big_Integer (if First then A else B)
                / Numbers.To_Big_Integer (Candidate_State.Candidate));
   end Witness_Factor;
   --  Supply the integer quotient for the selected input and candidate.

   procedure Lemma_Greatest (A, B : U64; D, K_A, K_B : Big_Integer) is
   begin
      null;
   end Lemma_Greatest;
   --  Evaluate the original greatest-divisor postcondition on a supplied probe.
end Gcd;

with Ada.Command_Line;
with Ada.Exceptions;
with Ada.Text_IO;
with Gcd; use Gcd;
with SPARK.Big_Integers; use SPARK.Big_Integers;
with Candidate_State;
with Judge_IO;
procedure Judge is
   Control : constant Boolean := Ada.Command_Line.Argument_Count > 0
     and then Ada.Command_Line.Argument (1) = "control";
   --  Whether to omit the greatest-divisor check while retaining common divisibility.

   procedure Check_Factors (A, B : U64; D, K_A, K_B : Big_Integer) with Ghost;
   --  Execute factor contracts and the selected greatest-divisor check.

   procedure Check_Factors (A, B : U64; D, K_A, K_B : Big_Integer) is
      First_Factor : constant Big_Integer := Witness_Factor (A, B, True);
      --  Checked quotient for the first input.
      Second_Factor : constant Big_Integer := Witness_Factor (A, B, False);
      --  Checked quotient for the second input.
   begin
      if not Control then
         Lemma_Greatest (A, B, D, K_A, K_B);
      end if;
   end Check_Factors;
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
               --  Candidate unsigned result.
               A : constant U64 := U64'Value (Ada.Text_IO.Get_Line);
               --  First input.
               B : constant U64 := U64'Value (Ada.Text_IO.Get_Line);
               --  Second input.
               D : constant Big_Integer := From_String (Ada.Text_IO.Get_Line);
               --  Greatest-divisor probe supplied by the generator.
               K_A : constant Big_Integer := From_String (Ada.Text_IO.Get_Line);
               --  Exact first-input quotient for the probe.
               K_B : constant Big_Integer := From_String (Ada.Text_IO.Get_Line);
               --  Exact second-input quotient for the probe.
               Result : U64;
               --  Candidate observed at the original function's return.
            begin
               Candidate_State.Candidate := Given;
               begin
                  Result := Compute_Gcd (A, B);
                  Check_Factors (A, B, D, K_A, K_B);
                  Ada.Text_IO.Put_Line ("VERDICT " & Id & " true true");
               exception
                  when E : others =>
                     Ada.Text_IO.Put_Line
                       ("VERDICT " & Id & " " & Judge_IO.Failure (E, "gcd.ads"));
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
--  Judge a candidate using original gcd contracts and the weakened control.
