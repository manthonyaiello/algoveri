with Polymul_Naive;
package Candidate_State is
   Candidate : Polymul_Naive.Vectors.Vector;
   --  Candidate product returned by the contract judge body.
end Candidate_State;
--  Share the candidate polynomial with the tested declaration.

with Candidate_State;
with Judge_IO;
package body Polymul_Naive is
   function Poly_Multiply (A, B : Vectors.Vector) return Vectors.Vector is
   begin
      Judge_IO.Entered := True;
      return Candidate_State.Candidate;
   end Poly_Multiply;
   --  Return the case's candidate for evaluation by the original contract.
end Polymul_Naive;

with Ada.Command_Line;
with Ada.Exceptions;
with Ada.Text_IO;
with Candidate_State;
with Judge_IO;
with Polymul_Naive; use Polymul_Naive;
procedure Judge is
   function Read_Vector return Vectors.Vector;
   --  Decode one length-prefixed coefficient vector.

   function Read_Vector return Vectors.Vector is
      Size : constant Natural := Natural'Value (Ada.Text_IO.Get_Line);
      --  Number of encoded coefficients.
      Result : Vectors.Vector;
      --  One-based native coefficient storage.
   begin
      for I in 1 .. Size loop
         Vectors.Append (Result, I64'Value (Ada.Text_IO.Get_Line));
      end loop;
      return Result;
   end Read_Vector;

   function Weak (A, B : Vectors.Vector) return Vectors.Vector
     with Pre => Vectors.Last_Index (A) > 0
       and then Vectors.Last_Index (B) > 0
       and then Vectors.Last_Index (A) <= 1000 - Vectors.Last_Index (B)
       and then Coeffs_Bounded (A) and then Coeffs_Bounded (B),
       Post => Vectors.Last_Index (Weak'Result)
         = Vectors.Last_Index (A) + Vectors.Last_Index (B) - 1;
   --  Judge output length with the original input restrictions.

   function Weak (A, B : Vectors.Vector) return Vectors.Vector is
   begin
      Judge_IO.Entered := True;
      return Candidate_State.Candidate;
   end Weak;

   Control : constant Boolean := Ada.Command_Line.Argument_Count > 0
     and then Ada.Command_Line.Argument (1) = "control";
   --  Whether to judge with the weakened contract.
begin
   Ada.Text_IO.Put_Line
     ("BOUNDS I64 " & I64'Image (I64'First) & " " & I64'Image (I64'Last)
      & " Natural " & Natural'Image (Natural'First) & " " & Natural'Image (Natural'Last));
   if not Ada.Text_IO.End_Of_File then
      declare
         Id : constant String := Ada.Text_IO.Get_Line;
         --  Stable case identifier.
      begin
         Judge_IO.Entered := False;
         begin
            declare
               A : constant Vectors.Vector := Read_Vector;
               --  Left input polynomial.
               B : constant Vectors.Vector := Read_Vector;
               --  Right input polynomial.
               Result : Vectors.Vector;
               --  Product returned by the tested declaration.
            begin
               Candidate_State.Candidate := Read_Vector;
               begin
                  if Control then
                     Result := Weak (A, B);
                  else
                     Result := Poly_Multiply (A, B);
                  end if;
                  Ada.Text_IO.Put_Line ("VERDICT " & Id & " true true");
               exception
                  when E : others =>
                     Ada.Text_IO.Put_Line
                       ("VERDICT " & Id & " " & Judge_IO.Failure
                          (E, (if Control then "judge.adb" else "polymul_naive.ads")));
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
--  Evaluate one candidate product against the original or weakened contract.
