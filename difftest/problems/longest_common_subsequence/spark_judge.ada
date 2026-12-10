with Longest_Common_Subsequence;
package Candidate_State is
   --  Share the machine-sized candidate with the tested function.
   Candidate : Longest_Common_Subsequence.Usize := 0;
   --  Candidate returned by the judge-side function body.
end Candidate_State;

with Candidate_State;
with Judge_IO;
package body Longest_Common_Subsequence is
   function Solve (S, T : Vectors.Vector) return Usize is
   begin
      Judge_IO.Entered := True;
      return Candidate_State.Candidate;
   end Solve;
   --  Return the case's candidate for the original contract to judge.
end Longest_Common_Subsequence;

with Ada.Command_Line;
with Ada.Exceptions;
with Ada.Text_IO;
with SPARK.Containers;
with Longest_Common_Subsequence; use Longest_Common_Subsequence;
with Candidate_State;
with Judge_IO;
procedure Judge is
   use type Usize;

   function Read_Vector return Vectors.Vector;
   --  Decode value-count runs using checked bulk vector appends.

   function Read_Vector return Vectors.Vector is
      Runs : constant Natural := Natural'Value (Ada.Text_IO.Get_Line);
      --  Number of consecutive equal-value groups in this sequence.
      Value : Vectors.Vector;
      --  One-based sequence passed to the original contract.
   begin
      for I in 1 .. Runs loop
         declare
            Item : constant Scalar := Scalar'Value (Ada.Text_IO.Get_Line);
            --  Repeated Unicode scalar value.
            Count : constant SPARK.Containers.Count_Type :=
              SPARK.Containers.Count_Type'Value (Ada.Text_IO.Get_Line);
            --  Number of occurrences in this run.
         begin
            Vectors.Append (Value, Item, Count);
         end;
      end loop;
      return Value;
   end Read_Vector;

   function Weak (S, T : Vectors.Vector) return Usize
     with Pre => Vectors.Last_Index (S) <= 3000
         and then Vectors.Last_Index (T) <= 3000,
       Post => Weak'Result <= Usize
         (Natural'Min (Vectors.Last_Index (S), Vectors.Last_Index (T)));
   --  Judge the candidate against only the necessary upper length bound.

   function Weak (S, T : Vectors.Vector) return Usize is
   begin
      Judge_IO.Entered := True;
      return Candidate_State.Candidate;
   end Weak;

   Control : constant Boolean := Ada.Command_Line.Argument_Count > 0
     and then Ada.Command_Line.Argument (1) = "control";
   --  Whether this invocation uses the weakened contract.
begin
   Ada.Text_IO.Put_Line
     ("BOUNDS Usize " & Usize'Image (Usize'First) & " " & Usize'Image (Usize'Last)
      & " Scalar " & Scalar'Image (Scalar'First_Valid)
      & " " & Scalar'Image (Scalar'Last_Valid));
   if not Ada.Text_IO.End_Of_File then
      declare
         Id : constant String := Ada.Text_IO.Get_Line;
         --  Stable case identifier.
      begin
         Judge_IO.Entered := False;
         begin
            Candidate_State.Candidate := Usize'Value (Ada.Text_IO.Get_Line);
            declare
               S : constant Vectors.Vector := Read_Vector;
               --  First input sequence.
               T : constant Vectors.Vector := Read_Vector;
               --  Second input sequence.
               Result : Usize;
               --  Candidate result observed at the contract boundary.
            begin
               begin
                  Result := (if Control then Weak (S, T) else Solve (S, T));
                  Ada.Text_IO.Put_Line ("VERDICT " & Id & " true true");
               exception
                  when E : others =>
                     Ada.Text_IO.Put_Line
                       ("VERDICT " & Id & " " & Judge_IO.Failure
                          (E, (if Control then "judge.adb"
                               else "longest_common_subsequence.ads")));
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
--  Judge a candidate length with the original or weakened LCS contract.
