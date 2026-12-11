with Integer_Exponential;
package Candidate_State is
   Candidate : Integer_Exponential.U64 := 0;
   --  Candidate returned by the contract judge body.
end Candidate_State;
--  Share the unsigned candidate with both contract bodies.

with Candidate_State;
with Judge_IO;
package body Integer_Exponential is
   function Exponentiation (B, E : U64) return U64 is
   begin
      Judge_IO.Entered := True;
      return Candidate_State.Candidate;
   end Exponentiation;
   --  Return the candidate for evaluation by the original contract.
end Integer_Exponential;
--  Evaluate the unchanged operation contract on a supplied candidate.

with Ada.Command_Line;
with Ada.Exceptions;
with Ada.Text_IO;
with SPARK.Big_Integers; use SPARK.Big_Integers;
with Integer_Exponential; use Integer_Exponential;
with Candidate_State;
with Judge_IO;
procedure Judge is
   use type U64;

   function Weak (B, E : U64) return U64
     with Pre =>
       Spec_Pow (Numbers.To_Big_Integer (B), Numbers.To_Big_Integer (E))
         <= Numbers.To_Big_Integer (U64'Last),
       Post => (if E = 0 then Weak'Result = 1 else True);
   --  Judge the power-fit precondition and zeroth-power output clause.

   function Weak (B, E : U64) return U64 is
   begin
      Judge_IO.Entered := True;
      return Candidate_State.Candidate;
   end Weak;
   --  Return the candidate under the weakened contract.

   Control : constant Boolean := Ada.Command_Line.Argument_Count > 0
     and then Ada.Command_Line.Argument (1) = "control";
   --  Whether this invocation evaluates the weakened contract.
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
               B : constant U64 := U64'Value (Ada.Text_IO.Get_Line);
               --  Natural base represented as an unsigned machine integer.
               E : constant U64 := U64'Value (Ada.Text_IO.Get_Line);
               --  Natural exponent represented as an unsigned machine integer.
               Given : constant U64 := U64'Value (Ada.Text_IO.Get_Line);
               --  Candidate power returned by the judge body.
               Result : U64;
               --  Result received from the tested function.
            begin
               Candidate_State.Candidate := Given;
               begin
                  Result := (if Control then Weak (B, E) else Exponentiation (B, E));
                  Ada.Text_IO.Put_Line ("VERDICT " & Id & " true true");
               exception
                  when Error : others =>
                     Ada.Text_IO.Put_Line
                       ("VERDICT " & Id & " " & Judge_IO.Failure
                          (Error, (if Control then "judge.adb" else "integer_exponential.ads")));
               end;
            end;
         exception
            when Error : others =>
               Ada.Text_IO.Put_Line
                 ("VERDICT " & Id & " error " & Ada.Exceptions.Exception_Name (Error));
         end;
      end;
   end if;
end Judge;
--  Judge natural exponentiation candidates under the original or weakened contract.
