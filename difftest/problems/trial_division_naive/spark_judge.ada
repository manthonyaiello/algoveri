with Judge_IO;
package body Trial_Division_Naive is
   function Check_Prime (N : U64) return Boolean is
   begin
      Judge_IO.Entered := True;
      return Judge_IO.Candidate = 1;
   end Check_Prime;
   --  Return the case's candidate for evaluation by the original contract.
end Trial_Division_Naive;

with Ada.Command_Line;
with Ada.Exceptions;
with Ada.Text_IO;
with Trial_Division_Naive; use Trial_Division_Naive;
with Judge_IO;
procedure Judge is
   use type U64;

   function Weak (N : U64) return Boolean
     with Post => (if Weak'Result then N > 1);
   --  Judge the candidate with only the primality threshold implication.

   function Weak (N : U64) return Boolean is
   begin
      Judge_IO.Entered := True;
      return Judge_IO.Candidate = 1;
   end Weak;

   Control : constant Boolean := Ada.Command_Line.Argument_Count > 0
     and then Ada.Command_Line.Argument (1) = "control";
   --  Whether this invocation evaluates the weakened contract.
begin
   Ada.Text_IO.Put_Line
     ("BOUNDS U64 " & U64'Image (U64'First) & " " & U64'Image (U64'Last));
   if not Ada.Text_IO.End_Of_File then
      declare
         Id : constant String := Ada.Text_IO.Get_Line;
         --  Stable identifier of the framed case.
      begin
         Judge_IO.Entered := False;
         begin
            declare
               Given : constant Boolean := Boolean'Value (Ada.Text_IO.Get_Line);
               --  Candidate primality result.
               N : constant U64 := U64'Value (Ada.Text_IO.Get_Line);
               --  Natural-number input represented as an unsigned integer.
               Result : Boolean;
               --  Candidate returned through the tested declaration.
            begin
               Judge_IO.Candidate := Boolean'Pos (Given);
               begin
                  if Control then
                     Result := Weak (N);
                  else
                     Result := Check_Prime (N);
                  end if;
                  Ada.Text_IO.Put_Line ("VERDICT " & Id & " true true");
               exception
                  when E : others =>
                     Ada.Text_IO.Put_Line
                       ("VERDICT " & Id & " " & Judge_IO.Failure
                          (E, (if Control then "judge.adb" else "trial_division_naive.ads")));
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
--  Evaluate one candidate against the original or weakened primality contract.
