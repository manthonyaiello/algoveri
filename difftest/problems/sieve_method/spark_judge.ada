with Sieve_Method;
package Candidate_State is
   --  Share the supplied primality flags with the contract body.
   Candidate : Sieve_Method.Vectors.Vector;
   --  Candidate output for the current case.
end Candidate_State;

with Candidate_State;
with Judge_IO;
package body Sieve_Method is
   function Sieve_Of_Eratosthenes (N : Usize) return Vectors.Vector is
   begin
      Judge_IO.Entered := True;
      return Candidate_State.Candidate;
   end Sieve_Of_Eratosthenes;
   --  Return the supplied candidate for evaluation by the original contract.
end Sieve_Method;

with Ada.Command_Line;
with Ada.Exceptions;
with Ada.Text_IO;
with Sieve_Method; use Sieve_Method;
with Candidate_State;
with Judge_IO;
procedure Judge is
   use type Usize;

   function Weak (N : Usize) return Vectors.Vector
     with Pre => N <= 100_000,
       Post => Vectors.Last_Index (Weak'Result) = Natural (N);
   --  Judge result length with unrestricted flag values.

   function Weak (N : Usize) return Vectors.Vector is
   begin
      Judge_IO.Entered := True;
      return Candidate_State.Candidate;
   end Weak;

   Control : constant Boolean := Ada.Command_Line.Argument_Count > 0
     and then Ada.Command_Line.Argument (1) = "control";
   --  Whether to evaluate the weakened contract.
begin
   Ada.Text_IO.Put_Line
     ("BOUNDS Usize " & Usize'Image (Usize'First) & " " & Usize'Image (Usize'Last)
      & " Natural " & Natural'Image (Natural'First) & " " & Natural'Image (Natural'Last));
   if not Ada.Text_IO.End_Of_File then
      declare
         Id : constant String := Ada.Text_IO.Get_Line;
         --  Stable case identifier.
      begin
         Judge_IO.Entered := False;
         begin
            declare
               N : constant Usize := Usize'Value (Ada.Text_IO.Get_Line);
               --  Half-open interval bound.
               Size : constant Natural := Natural'Value (Ada.Text_IO.Get_Line);
               --  Candidate flag count.
               Result : Vectors.Vector;
               --  Output evaluated by the contract.
            begin
               Vectors.Clear (Candidate_State.Candidate);
               for I in 1 .. Size loop
                  Vectors.Append
                    (Candidate_State.Candidate, Boolean'Value (Ada.Text_IO.Get_Line));
               end loop;
               begin
                  if Control then
                     Result := Weak (N);
                  else
                     Result := Sieve_Of_Eratosthenes (N);
                  end if;
                  Ada.Text_IO.Put_Line ("VERDICT " & Id & " true true");
               exception
                  when E : others =>
                     Ada.Text_IO.Put_Line
                       ("VERDICT " & Id & " " & Judge_IO.Failure
                          (E, (if Control then "judge.adb" else "sieve_method.ads")));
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
--  Judge candidate flags against the original or weakened sieve contract.
