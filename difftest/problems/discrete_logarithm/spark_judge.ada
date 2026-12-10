with Discrete_Logarithm;
package Candidate_State is
   --  Share the optional output with the tested function.
   Candidate : Discrete_Logarithm.Optional_Exponent;
   --  Candidate returned by the contract judge body.
end Candidate_State;

with Candidate_State;
with Judge_IO;
package body Discrete_Logarithm is
   function Discrete_Log_Naive (G, H, P : U64) return Optional_Exponent is
   begin
      Judge_IO.Entered := True;
      return Candidate_State.Candidate;
   end Discrete_Log_Naive;
   --  Return the case's candidate under the unchanged original contract.
end Discrete_Logarithm;

with Ada.Command_Line;
with Ada.Exceptions;
with Ada.Text_IO;
with Discrete_Logarithm; use Discrete_Logarithm;
with Candidate_State;
with Judge_IO;
procedure Judge is
   use type U64;

   function Weak (G, H, P : U64) return Optional_Exponent
     with Pre => P > 1,
       Post =>
         (if Weak'Result.Present then
            Is_Discrete_Log (G, H, P, Weak'Result.Value)
            and then Weak'Result.Value < P
          else
            (for all K in U64 range 0 .. P - 1 =>
               not Is_Discrete_Log (G, H, P, K)));
   --  Judge the modular equation and range with unrestricted solution minimality.

   function Weak (G, H, P : U64) return Optional_Exponent is
   begin
      Judge_IO.Entered := True;
      return Candidate_State.Candidate;
   end Weak;

   Control : constant Boolean := Ada.Command_Line.Argument_Count > 0
     and then Ada.Command_Line.Argument (1) = "control";
   --  Whether to execute the weakened contract.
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
               G : constant U64 := U64'Value (Ada.Text_IO.Get_Line);
               --  Base of the modular power.
               H : constant U64 := U64'Value (Ada.Text_IO.Get_Line);
               --  Target residue before reduction modulo P.
               P : constant U64 := U64'Value (Ada.Text_IO.Get_Line);
               --  Input modulus.
               Present : constant Boolean := Boolean'Value (Ada.Text_IO.Get_Line);
               --  Whether the candidate supplies an exponent.
               Result : Optional_Exponent;
               --  Output observed through the selected contract.
            begin
               Candidate_State.Candidate :=
                 (if Present then
                    (Present => True, Value => U64'Value (Ada.Text_IO.Get_Line))
                  else (Present => False));
               begin
                  Result := (if Control then Weak (G, H, P) else Discrete_Log_Naive (G, H, P));
                  Ada.Text_IO.Put_Line ("VERDICT " & Id & " true true");
               exception
                  when E : others =>
                     Ada.Text_IO.Put_Line
                       ("VERDICT " & Id & " " & Judge_IO.Failure
                          (E, (if Control then "judge.adb" else "discrete_logarithm.ads")));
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
--  Judge the original or weakened least-discrete-logarithm contract.
