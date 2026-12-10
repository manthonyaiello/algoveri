with Interfaces;
package Candidate_State is
   Candidate : Interfaces.Unsigned_64 := 0;
   --  Candidate output supplied to the tested function.
end Candidate_State;

with Candidate_State;
with Judge_IO;
package body Fast_Exponential is
   function Exponentiation (B, E : U64) return U64 is
   begin
      Judge_IO.Entered := True;
      return Candidate_State.Candidate;
   end Exponentiation;
   --  Return the candidate for evaluation by the original contracts.
end Fast_Exponential;

with Ada.Command_Line;
with Ada.Exceptions;
with Ada.Text_IO;
with Fast_Exponential; use Fast_Exponential;
with SPARK.Big_Integers; use SPARK.Big_Integers;
with Candidate_State;
with Judge_IO;
procedure Judge is
   use type U64;

   function Weak (B, E : U64) return U64
     with Pre => Spec_Pow (Numbers.To_Big_Integer (B), E)
                   <= Numbers.To_Big_Integer (U64'Last),
       Post => Numbers.To_Big_Integer (Weak'Result) >= 0;
   --  Judge a nonnegative candidate without requiring exact power equality.

   function Weak (B, E : U64) return U64 is
   begin
      Judge_IO.Entered := True;
      return Candidate_State.Candidate;
   end Weak;

   Control : constant Boolean := Ada.Command_Line.Argument_Count > 0
     and then Ada.Command_Line.Argument (1) = "control";
   --  Whether to use the weakened contract.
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
               --  Candidate power.
               B : constant U64 := U64'Value (Ada.Text_IO.Get_Line);
               --  Input base.
               E : constant U64 := U64'Value (Ada.Text_IO.Get_Line);
               --  Input exponent.
               Result : U64;
               --  Candidate observed through the contract-bearing function.
            begin
               Candidate_State.Candidate := Given;
               begin
                  if Control then
                     Result := Weak (B, E);
                  else
                     Result := Exponentiation (B, E);
                  end if;
                  Ada.Text_IO.Put_Line ("VERDICT " & Id & " true true");
               exception
                  when Occurrence : others =>
                     Ada.Text_IO.Put_Line
                       ("VERDICT " & Id & " " & Judge_IO.Failure
                          (Occurrence, (if Control then "judge.adb" else "fast_exponential.ads")));
               end;
            end;
         exception
            when Occurrence : others =>
               Ada.Text_IO.Put_Line ("VERDICT " & Id & " error "
                 & Ada.Exceptions.Exception_Name (Occurrence));
         end;
      end;
   end if;
end Judge;
--  Decide a candidate with the unchanged original or weakened power contract.
