with Polymul_Karatsuba;
package Candidate_State is
   --  Share the candidate coefficient vector with the contract body.
   Candidate : Polymul_Karatsuba.Vectors.Vector;
   --  Candidate supplied by the current case.
end Candidate_State;

with Candidate_State;
with Judge_IO;
package body Polymul_Karatsuba is
   function Poly_Multiply (A, B : Vectors.Vector) return Vectors.Vector is
   begin
      Judge_IO.Entered := True;
      return Candidate_State.Candidate;
   end Poly_Multiply;
   --  Return the candidate for evaluation by the original contract.
end Polymul_Karatsuba;

with Ada.Command_Line;
with Ada.Exceptions;
with Ada.Text_IO;
with Polymul_Karatsuba; use Polymul_Karatsuba;
with Candidate_State;
with Judge_IO;
procedure Judge is
   function Read_Vector return Vectors.Vector;
   --  Read an ascending-degree vector from its length and decimal coefficients.

   function Read_Vector return Vectors.Vector is
      Size : constant Natural := Natural'Value (Ada.Text_IO.Get_Line);
      --  Number of framed coefficients.
      Result : Vectors.Vector;
      --  One-based coefficient representation.
   begin
      for I in 1 .. Size loop
         Vectors.Append (Result, I64'Value (Ada.Text_IO.Get_Line));
      end loop;
      return Result;
   end Read_Vector;

   function Weak (A, B : Vectors.Vector) return Vectors.Vector
     with Pre => Vectors.Last_Index (A) > 0
       and then Vectors.Last_Index (B) > 0
       and then Vectors.Last_Index (A) <= 1000
       and then Vectors.Last_Index (B) <= 1000 - Vectors.Last_Index (A)
       and then Is_Power_Of_2 (Vectors.Last_Index (A))
       and then Is_Power_Of_2 (Vectors.Last_Index (B))
       and then Vectors.Last_Index (A) = Vectors.Last_Index (B)
       and then Coeffs_Bounded (A)
       and then Coeffs_Bounded (B),
       Post => Vectors.Last_Index (Weak'Result)
         = Vectors.Last_Index (A) + Vectors.Last_Index (B) - 1;
   --  Judge the original input predicate and candidate length.

   function Weak (A, B : Vectors.Vector) return Vectors.Vector is
   begin
      Judge_IO.Entered := True;
      return Candidate_State.Candidate;
   end Weak;

   Control : constant Boolean := Ada.Command_Line.Argument_Count > 0
     and then Ada.Command_Line.Argument (1) = "control";
   --  Whether the weakened contract is selected.
begin
   Ada.Text_IO.Put_Line
     ("BOUNDS I64 " & I64'Image (I64'First) & " " & I64'Image (I64'Last)
      & " Natural " & Natural'Image (Natural'First) & " " & Natural'Image (Natural'Last));
   if not Ada.Text_IO.End_Of_File then
      declare
         Id : constant String := Ada.Text_IO.Get_Line;
         --  Stable identifier of the candidate record.
      begin
         Judge_IO.Entered := False;
         begin
            declare
               A : constant Vectors.Vector := Read_Vector;
               --  First input polynomial.
               B : constant Vectors.Vector := Read_Vector;
               --  Second input polynomial.
               Result : Vectors.Vector;
               --  Candidate returned through the tested declaration.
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
                          (E, (if Control then "judge.adb" else "polymul_karatsuba.ads")));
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
--  Judge polynomial candidates using the original or weakened contract.
