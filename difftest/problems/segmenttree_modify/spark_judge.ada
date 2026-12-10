with Segmenttree_Modify;
package Candidate_State is
   --  Transfer the constructed candidate through the judge body.
   Candidate : Segmenttree_Modify.Tree := null;
   --  Owned candidate assigned to the procedure's output parameter.
end Candidate_State;

with Candidate_State;
with Judge_IO;
package body Segmenttree_Modify is
   procedure Modify (T : in out Tree; Index, Value : U64) is
   begin
      Judge_IO.Entered := True;
      T := Candidate_State.Candidate;
      Candidate_State.Candidate := null;
   end Modify;
   --  Assign the candidate so the original contract judges its result.
end Segmenttree_Modify;

with Ada.Command_Line;
with Ada.Exceptions;
with Ada.Text_IO;
with Segmenttree_Modify; use Segmenttree_Modify;
with Candidate_State;
with Judge_IO;
procedure Judge is
   pragma Unevaluated_Use_Of_Old (Allow);
   use type U64;

   function Read_Tree return Tree;
   --  Build an owned tree from preorder node and empty markers.

   function Read_Tree return Tree is
      Marker : constant String := Ada.Text_IO.Get_Line;
      --  Marker for the current optional node.
   begin
      if Marker = "E" then
         return null;
      elsif Marker = "N" then
         declare
            Value : constant U64 := U64'Value (Ada.Text_IO.Get_Line);
            --  Stored maximum at this node.
            Low : constant U64 := U64'Value (Ada.Text_IO.Get_Line);
            --  Inclusive endpoint of the interval.
            High : constant U64 := U64'Value (Ada.Text_IO.Get_Line);
            --  Exclusive endpoint of the interval.
            Left : constant Tree := Read_Tree;
            --  Independently owned left child.
            Right : constant Tree := Read_Tree;
            --  Independently owned right child.
         begin
            return new Node'(Value, Low, High, Left, Right);
         end;
      else
         raise Constraint_Error;
      end if;
   end Read_Tree;

   procedure Weak (T : in out Tree; Index, Value : U64)
     with Pre => Is_Segment_Tree (T)
       and then T.Low <= Index and then Index < T.High,
       Post => Is_Segment_Tree (T)
         and then T.Low = T.Low'Old and then T.High = T.High'Old;
   --  Judge output validity and endpoints with unrestricted leaf values.

   procedure Weak (T : in out Tree; Index, Value : U64) is
   begin
      Judge_IO.Entered := True;
      T := Candidate_State.Candidate;
      Candidate_State.Candidate := null;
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
               Index : constant U64 := U64'Value (Ada.Text_IO.Get_Line);
               --  Leaf index selected for replacement.
               Value : constant U64 := U64'Value (Ada.Text_IO.Get_Line);
               --  Replacement leaf value.
               T : Tree := Read_Tree;
               --  Owned input tree evaluated by the precondition.
            begin
               Candidate_State.Candidate := Read_Tree;
               begin
                  if Control then
                     Weak (T, Index, Value);
                  else
                     Modify (T, Index, Value);
                  end if;
                  Ada.Text_IO.Put_Line ("VERDICT " & Id & " true true");
               exception
                  when E : others =>
                     Ada.Text_IO.Put_Line
                       ("VERDICT " & Id & " " & Judge_IO.Failure
                          (E, (if Control then "judge.adb" else "segmenttree_modify.ads")));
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
--  Evaluate one segment-tree candidate through the original or weakened contract.
