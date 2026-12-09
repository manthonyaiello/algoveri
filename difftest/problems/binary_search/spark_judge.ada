with Judge_IO;
package body Binary_Search is
   procedure Lower_Bound
     (Seq : Vectors.Vector; Target : Int32; Result : out Natural) is
   begin
      Judge_IO.Entered := True;
      Result := Judge_IO.Candidate;
   end Lower_Bound;
end Binary_Search;

with Ada.Command_Line;
with Ada.Exceptions;
with Ada.Environment_Variables;
with Ada.Text_IO;
with Binary_Search; use Binary_Search;
with Judge_IO;
procedure Judge is
   procedure Weak (Seq : Vectors.Vector; Target : Int32; Result : out Natural)
     with Pre => Vectors.Last_Index (Seq) <= 16#7FFF_FFFF# and then Is_Sorted (Seq),
       Post => Result <= Vectors.Last_Index (Seq);
   --  Judge a boundary using the weakened partition contract.

   procedure Weak (Seq : Vectors.Vector; Target : Int32; Result : out Natural) is
   begin
      Judge_IO.Entered := True;
      Result := Judge_IO.Candidate;
   end Weak;

   Control : constant Boolean := Ada.Command_Line.Argument_Count > 0
     and then Ada.Command_Line.Argument (1) = "control";
   --  Whether this action judges the weakened contract.
begin
   Ada.Text_IO.Put_Line
     ("BOUNDS " & Int32'Image (Int32'First) & " " & Int32'Image (Int32'Last)
      & " " & Natural'Image (Natural'First) & " " & Natural'Image (Natural'Last));
   if not Ada.Text_IO.End_Of_File then
      declare
         Id : constant String := Ada.Text_IO.Get_Line;
         --  Stable case identifier.
      begin
         Judge_IO.Entered := False;
         begin
            declare
               Given : constant Natural := Natural'Value (Ada.Text_IO.Get_Line);
               --  Candidate boundary.
               Target : constant Int32 := Int32'Value (Ada.Text_IO.Get_Line);
               --  Search target.
               Size : constant Natural := Natural'Value (Ada.Text_IO.Get_Line);
               --  Number of sequence elements.
               Seq : Vectors.Vector;
               --  One-based representation of the input sequence.
               Result : Natural;
               --  Boundary returned by the judge body.
            begin
               for I in 1 .. Size loop
                  Vectors.Append (Seq, Int32'Value (Ada.Text_IO.Get_Line));
               end loop;
               Judge_IO.Candidate := Given;
               begin
                  if Ada.Environment_Variables.Value ("DIFFTEST_FAULT_CASE", "") = Id then
                     raise Program_Error;
                  end if;
                  if Control then
                     Weak (Seq, Target, Result);
                  else
                     Lower_Bound (Seq, Target, Result);
                  end if;
                  Ada.Text_IO.Put_Line ("VERDICT " & Id & " true true");
               exception
                  when E : others =>
                     Ada.Text_IO.Put_Line
                       ("VERDICT " & Id & " " & Judge_IO.Failure
                          (E, (if Control then "judge.adb" else "binary_search.ads")));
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
