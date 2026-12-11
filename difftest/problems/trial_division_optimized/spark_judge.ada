package Candidate_State is
   Candidate : Boolean := False;
   --  Boolean supplied to the contract-only function body.
end Candidate_State;
--  Share the candidate with the judge-side function.

with Candidate_State;
with Judge_IO;
package body Trial_Division_Optimized is
   function Check_Prime (N : U64) return Boolean is
   begin
      Judge_IO.Entered := True;
      return Candidate_State.Candidate;
   end Check_Prime;
   --  Return the supplied candidate under the original contract.
end Trial_Division_Optimized;

with Ada.Command_Line;
with Ada.Exceptions;
with Ada.Text_IO;
with Trial_Division_Optimized; use Trial_Division_Optimized;
with Candidate_State;
with Judge_IO;
procedure Judge is
   use type U64;

   function Weak (N : U64) return Boolean
     with Post => (if Weak'Result then N > 1);
   --  Check the candidate's lower primality bound.

   function Weak (N : U64) return Boolean is
   begin
      Judge_IO.Entered := True;
      return Candidate_State.Candidate;
   end Weak;
   --  Return the supplied candidate under the weakened contract.

   Control : constant Boolean := Ada.Command_Line.Argument_Count > 0
     and then Ada.Command_Line.Argument (1) = "control";
   --  Whether this action uses the weakened contract.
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
            Candidate_State.Candidate := Boolean'Value (Ada.Text_IO.Get_Line);
            declare
               N : constant U64 := U64'Value (Ada.Text_IO.Get_Line);
               --  Input natural in the original machine representation.
               Result : Boolean;
               --  Candidate observed through the tested declaration.
            begin
               begin
                  Result := (if Control then Weak (N) else Check_Prime (N));
                  Ada.Text_IO.Put_Line ("VERDICT " & Id & " true true");
               exception
                  when E : others =>
                     Ada.Text_IO.Put_Line
                       ("VERDICT " & Id & " " & Judge_IO.Failure
                          (E, (if Control then "judge.adb"
                               else "trial_division_optimized.ads")));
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
--  Judge each candidate with the original or weakened primality contract.
