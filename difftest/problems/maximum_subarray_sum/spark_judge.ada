with Maximum_Subarray_Sum;
package Candidate_State is
   Candidate : Maximum_Subarray_Sum.I64 := 0;
   --  Candidate sum returned by the tested function body.
end Candidate_State;
--  Share the candidate with the judge-side function body.

with Candidate_State;
with Judge_IO;
package body Maximum_Subarray_Sum is
   function Max_Subarray_Sum (Seq : Vectors.Vector) return I64 is
   begin
      Judge_IO.Entered := True;
      return Candidate_State.Candidate;
   end Max_Subarray_Sum;
   --  Return the case's candidate for evaluation by the original contract.
end Maximum_Subarray_Sum;

with Ada.Command_Line;
with Ada.Exceptions;
with Ada.Text_IO;
with Maximum_Subarray_Sum; use Maximum_Subarray_Sum;
with SPARK.Big_Integers; use SPARK.Big_Integers;
with Candidate_State;
with Judge_IO;
procedure Judge is
   use type I32, I64;

   function Weak (Seq : Vectors.Vector) return I64
     with Pre => Vectors.Last_Index (Seq) in 1 .. 100_000,
       Post =>
         (for all I in 0 .. Vectors.Last_Index (Seq) =>
            (for all J in I .. Vectors.Last_Index (Seq) =>
               Spec_Sum (Seq, I, J) <= Numbers.To_Big_Integer (Weak'Result)));
   --  Judge an upper bound with unrestricted attainment.

   function Weak (Seq : Vectors.Vector) return I64 is
   begin
      Judge_IO.Entered := True;
      return Candidate_State.Candidate;
   end Weak;

   Control : constant Boolean := Ada.Command_Line.Argument_Count > 0
     and then Ada.Command_Line.Argument (1) = "control";
   --  Whether this action judges the weakened contract.
begin
   Ada.Text_IO.Put_Line
     ("BOUNDS I32 " & I32'Image (I32'First) & " " & I32'Image (I32'Last)
      & " I64 " & I64'Image (I64'First) & " " & I64'Image (I64'Last));
   if not Ada.Text_IO.End_Of_File then
      declare
         Id : constant String := Ada.Text_IO.Get_Line;
         --  Stable case identifier.
      begin
         Judge_IO.Entered := False;
         begin
            declare
               Given : constant I64 := I64'Value (Ada.Text_IO.Get_Line);
               --  Candidate sum supplied to the tested body.
               Size : constant Natural := Natural'Value (Ada.Text_IO.Get_Line);
               --  Number of input elements.
               Seq : Vectors.Vector;
               --  One-based representation of the input list.
               Result : I64;
               --  Sum returned by the tested function.
            begin
               for I in 1 .. Size loop
                  Vectors.Append (Seq, I32'Value (Ada.Text_IO.Get_Line));
               end loop;
               Candidate_State.Candidate := Given;
               begin
                  if Control then
                     Result := Weak (Seq);
                  else
                     Result := Max_Subarray_Sum (Seq);
                  end if;
                  Ada.Text_IO.Put_Line ("VERDICT " & Id & " true true");
               exception
                  when E : others =>
                     Ada.Text_IO.Put_Line
                       ("VERDICT " & Id & " " & Judge_IO.Failure
                          (E, (if Control then "judge.adb" else "maximum_subarray_sum.ads")));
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
--  Judge a candidate sum with the original or weakened maximum-subarray contract.
