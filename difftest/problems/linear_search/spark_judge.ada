with Linear_Search;
package Candidate_State is
   --  Share the candidate boundary with the tested function.
   Candidate : Linear_Search.Usize := 0;
   --  Boundary returned by the contract judge body.
end Candidate_State;

with Candidate_State;
with Judge_IO;
package body Linear_Search is
   function Lower_Bound (Seq : Vectors.Vector; Target : Int32) return Usize is
   begin
      Judge_IO.Entered := True;
      return Candidate_State.Candidate;
   end Lower_Bound;
   --  Return the case's candidate for evaluation by the original contract.
end Linear_Search;

with Ada.Command_Line;
with Ada.Exceptions;
with Ada.Text_IO;
with Linear_Search; use Linear_Search;
with Candidate_State;
with Judge_IO;
procedure Judge is
   use type Usize;

   function Weak (Seq : Vectors.Vector; Target : Int32) return Usize
     with Pre => Vectors.Last_Index (Seq) <= 16#7FFF_FFFF# and then Is_Sorted (Seq),
       Post => Weak'Result <= Usize (Vectors.Last_Index (Seq));
   --  Judge a boundary with the size bound and unrestricted partition.

   function Weak (Seq : Vectors.Vector; Target : Int32) return Usize is
   begin
      Judge_IO.Entered := True;
      return Candidate_State.Candidate;
   end Weak;

   Control : constant Boolean := Ada.Command_Line.Argument_Count > 0
     and then Ada.Command_Line.Argument (1) = "control";
   --  Whether this action judges the weakened contract.
begin
   Ada.Text_IO.Put_Line
     ("BOUNDS Int32 " & Int32'Image (Int32'First) & " " & Int32'Image (Int32'Last)
      & " Usize " & Usize'Image (Usize'First) & " " & Usize'Image (Usize'Last)
      & " Natural " & Natural'Image (Natural'First) & " " & Natural'Image (Natural'Last));
   if not Ada.Text_IO.End_Of_File then
      declare
         Id : constant String := Ada.Text_IO.Get_Line;
         --  Stable case identifier.
      begin
         Judge_IO.Entered := False;
         begin
            declare
               Given : constant Usize := Usize'Value (Ada.Text_IO.Get_Line);
               --  Candidate boundary.
               Target : constant Int32 := Int32'Value (Ada.Text_IO.Get_Line);
               --  Search target.
               Size : constant Natural := Natural'Value (Ada.Text_IO.Get_Line);
               --  Number of sequence elements.
               Seq : Vectors.Vector;
               --  One-based representation of the input sequence.
               Result : Usize;
               --  Boundary returned by the judge body.
            begin
               for I in 1 .. Size loop
                  Vectors.Append (Seq, Int32'Value (Ada.Text_IO.Get_Line));
               end loop;
               Candidate_State.Candidate := Given;
               begin
                  if Control then
                     Result := Weak (Seq, Target);
                  else
                     Result := Lower_Bound (Seq, Target);
                  end if;
                  Ada.Text_IO.Put_Line ("VERDICT " & Id & " true true");
               exception
                  when E : others =>
                     Ada.Text_IO.Put_Line
                       ("VERDICT " & Id & " " & Judge_IO.Failure
                          (E, (if Control then "judge.adb" else "linear_search.ads")));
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
--  Judge input-output pairs against the original or weakened boundary contract.
