with Linearsys_Gf2;
package Candidate_State is
   Candidate : Linearsys_Gf2.Optional_Vector;
   --  Candidate returned by the tested function.
end Candidate_State;
--  Share the decoded output with the candidate-returning body.

with Candidate_State;
with Judge_IO;
package body Linearsys_Gf2 is
   function Solve_Linear_System_Gf2
     (Matrix : Matrices.Vector; B : Vectors.Vector) return Optional_Vector is
   begin
      Judge_IO.Entered := True;
      return Candidate_State.Candidate;
   end Solve_Linear_System_Gf2;
   --  Return the candidate so the original function contracts judge it.

   procedure Lemma_No_Solution
     (Matrix : Matrices.Vector; B, X : Vectors.Vector) is
   begin
      null;
   end Lemma_No_Solution;
   --  Let the original ghost contracts test the supplied binary assignment.
end Linearsys_Gf2;

with Ada.Command_Line;
with Ada.Exceptions;
with Ada.Text_IO;
with Candidate_State;
with Judge_IO;
with Linearsys_Gf2; use Linearsys_Gf2;
procedure Judge is
   pragma Assertion_Policy (Ghost => Check);

   function Read_Vector return Vectors.Vector is
      Size : constant Natural := Natural'Value (Ada.Text_IO.Get_Line);
      --  Length of this framed vector.
      Result : Vectors.Vector;
      --  Decoded entries in their original order.
   begin
      for I in 1 .. Size loop
         Vectors.Append (Result, U64'Value (Ada.Text_IO.Get_Line));
      end loop;
      return Result;
   end Read_Vector;
   --  Decode one vector without constraining its entries to binary values.

   function Read_Matrix return Matrices.Vector is
      Size : constant Natural := Natural'Value (Ada.Text_IO.Get_Line);
      --  Number of separately framed rows.
      Result : Matrices.Vector;
      --  Decoded matrix preserving ragged row lengths.
   begin
      for I in 1 .. Size loop
         Matrices.Append (Result, Read_Vector);
      end loop;
      return Result;
   end Read_Matrix;
   --  Decode all rows independently.

   function Weak
     (Matrix : Matrices.Vector; B : Vectors.Vector) return Optional_Vector
     with Pre => Matrices.Last_Index (Matrix) in 1 .. 100
       and then Vectors.Last_Index (Matrices.Element (Matrix, 1)) in 1 .. 100
       and then Matrices.Last_Index (Matrix) = Vectors.Last_Index (B)
       and then Is_Binary_Matrix
         (Matrix, Matrices.Last_Index (Matrix),
          Vectors.Last_Index (Matrices.Element (Matrix, 1)))
       and then Is_Binary_Vector (B);
   --  Retain the original input predicate while accepting any candidate output.

   function Weak
     (Matrix : Matrices.Vector; B : Vectors.Vector) return Optional_Vector is
   begin
      Judge_IO.Entered := True;
      return Candidate_State.Candidate;
   end Weak;

   procedure Check_Assignments
     (Matrix : Matrices.Vector; B : Vectors.Vector;
      X : in out Vectors.Vector; Position : Positive) with Ghost;
   --  Execute the original no-solution lemma on every binary assignment.

   procedure Check_Assignments
     (Matrix : Matrices.Vector; B : Vectors.Vector;
      X : in out Vectors.Vector; Position : Positive) is
   begin
      if Position > Vectors.Last_Index (X) then
         Lemma_No_Solution (Matrix, B, X);
      else
         Vectors.Replace_Element (X, Position, 0);
         Check_Assignments (Matrix, B, X, Position + 1);
         Vectors.Replace_Element (X, Position, 1);
         Check_Assignments (Matrix, B, X, Position + 1);
      end if;
   end Check_Assignments;

   procedure Check_None (Matrix : Matrices.Vector; B : Vectors.Vector) with Ghost;
   --  Initialize a binary vector and test the complete no-solution contract.

   procedure Check_None (Matrix : Matrices.Vector; B : Vectors.Vector) is
      X : Vectors.Vector;
      --  Assignment updated by the binary enumeration.
   begin
      for I in 1 .. Vectors.Last_Index (Matrices.Element (Matrix, 1)) loop
         Vectors.Append (X, 0);
      end loop;
      Check_Assignments (Matrix, B, X, 1);
   end Check_None;

   Control : constant Boolean := Ada.Command_Line.Argument_Count > 0
     and then Ada.Command_Line.Argument (1) = "control";
   --  Whether the action selects the weakened output contract.
begin
   Ada.Text_IO.Put_Line
     ("BOUNDS U64 " & U64'Image (U64'First) & " " & U64'Image (U64'Last));
   if not Ada.Text_IO.End_Of_File then
      declare
         Id : constant String := Ada.Text_IO.Get_Line;
         --  Case identifier echoed in the verdict.
      begin
         Judge_IO.Entered := False;
         begin
            declare
               Matrix : constant Matrices.Vector := Read_Matrix;
               --  Input matrix with its stored row lengths.
               B : constant Vectors.Vector := Read_Vector;
               --  Input right-hand side.
               Marker : constant String := Ada.Text_IO.Get_Line;
               --  Optional-output discriminant.
               Result : Optional_Vector;
               --  Returned candidate after function contract evaluation.
            begin
               if Marker = "none" then
                  Candidate_State.Candidate := (Present => False);
               elsif Marker = "some" then
                  Candidate_State.Candidate := (Present => True, Value => Read_Vector);
               else
                  raise Constraint_Error;
               end if;
               begin
                  if Control then
                     Result := Weak (Matrix, B);
                  else
                     Result := Solve_Linear_System_Gf2 (Matrix, B);
                     if not Result.Present then
                        Check_None (Matrix, B);
                     end if;
                  end if;
                  Ada.Text_IO.Put_Line ("VERDICT " & Id & " true true");
               exception
                  when E : others =>
                     Ada.Text_IO.Put_Line
                       ("VERDICT " & Id & " " & Judge_IO.Failure
                          (E, (if Control then "judge.adb" else "linearsys_gf2.ads")));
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
--  Execute the original function and finite family of original ghost contracts.
