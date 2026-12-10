with Matrix_Multiplication;
package Candidate_State is
   Candidate : Matrix_Multiplication.Matrices.Vector;
   --  Matrix supplied as the candidate output.
end Candidate_State;
--  Share the decoded candidate with the contract judge body.

with Candidate_State;
with Judge_IO;
package body Matrix_Multiplication is
   function Matrix_Multiply (A, B : Matrices.Vector) return Matrices.Vector is
   begin
      Judge_IO.Entered := True;
      return Candidate_State.Candidate;
   end Matrix_Multiply;
   --  Return the supplied candidate for evaluation by the original contract.
end Matrix_Multiplication;

with Ada.Command_Line;
with Ada.Exceptions;
with Ada.Text_IO;
with Matrix_Multiplication; use Matrix_Multiplication;
with Candidate_State;
with Judge_IO;
procedure Judge is
   use type U64;

   function Read_Matrix return Matrices.Vector;
   --  Decode row counts and widths into independent nested vectors.

   function Read_Matrix return Matrices.Vector is
      Count : constant Natural := Natural'Value (Ada.Text_IO.Get_Line);
      --  Number of rows in this matrix.
      Result : Matrices.Vector;
      --  Constructed matrix preserving every row width.
   begin
      for I in 1 .. Count loop
         declare
            Width : constant Natural := Natural'Value (Ada.Text_IO.Get_Line);
            --  Number of cells in the next row.
            Row : Rows.Vector;
            --  Constructed row of machine values.
         begin
            for J in 1 .. Width loop
               Rows.Append (Row, U64'Value (Ada.Text_IO.Get_Line));
            end loop;
            Matrices.Append (Result, Row);
         end;
      end loop;
      return Result;
   end Read_Matrix;

   function Weak (A, B : Matrices.Vector) return Matrices.Vector
     with Pre => Matrices.Last_Index (A) in 1 .. 10
       and then Matrices.Last_Index (B) in 1 .. 10
       and then Rows.Last_Index (Matrices.Element (B, 1)) <= 10
       and then Is_Valid_Matrix
         (A, Matrices.Last_Index (A), Matrices.Last_Index (B))
       and then Is_Valid_Matrix
         (B, Matrices.Last_Index (B), Rows.Last_Index (Matrices.Element (B, 1)))
       and then (for all I in 1 .. Matrices.Last_Index (A) =>
                   (for all J in 1 .. Rows.Last_Index (Matrices.Element (A, I)) =>
                      Rows.Element (Matrices.Element (A, I), J) <= 100))
       and then (for all I in 1 .. Matrices.Last_Index (B) =>
                   (for all J in 1 .. Rows.Last_Index (Matrices.Element (B, I)) =>
                      Rows.Element (Matrices.Element (B, I), J) <= 100)),
       Post => Matrices.Last_Index (Weak'Result) = Matrices.Last_Index (A)
         and then Rows.Last_Index (Matrices.Element (Weak'Result, 1))
           = Rows.Last_Index (Matrices.Element (B, 1))
         and then Is_Valid_Matrix
           (Weak'Result, Matrices.Last_Index (A),
            Rows.Last_Index (Matrices.Element (B, 1)));
   --  Judge the original input and output dimensions without cell equalities.

   function Weak (A, B : Matrices.Vector) return Matrices.Vector is
   begin
      Judge_IO.Entered := True;
      return Candidate_State.Candidate;
   end Weak;

   Control : constant Boolean := Ada.Command_Line.Argument_Count > 0
     and then Ada.Command_Line.Argument (1) = "control";
   --  Whether this invocation uses the weakened contract.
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
               A : constant Matrices.Vector := Read_Matrix;
               --  Left input matrix.
               B : constant Matrices.Vector := Read_Matrix;
               --  Right input matrix.
            begin
               Candidate_State.Candidate := Read_Matrix;
               begin
                  declare
                     Result : constant Matrices.Vector :=
                       (if Control then Weak (A, B) else Matrix_Multiply (A, B));
                     --  Observed output after contract evaluation.
                  begin
                     Ada.Text_IO.Put_Line ("VERDICT " & Id & " true true");
                  end;
               exception
                  when E : others =>
                     Ada.Text_IO.Put_Line
                       ("VERDICT " & Id & " " & Judge_IO.Failure
                          (E, (if Control then "judge.adb" else "matrix_multiplication.ads")));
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
--  Judge one candidate using the original or weakened matrix contract.
