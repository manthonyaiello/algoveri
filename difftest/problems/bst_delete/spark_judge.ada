with Bst_Delete;
package Candidate_State is
   --  Share the constructed candidate with the tested procedure.
   Candidate : Bst_Delete.Tree := null;
   --  Owned candidate transferred by the contract judge body.
end Candidate_State;

with Candidate_State;
with Judge_IO;
package body Bst_Delete is
   procedure Delete (T : in out Tree; Value : U64) is
   begin
      Judge_IO.Entered := True;
      T := Candidate_State.Candidate;
      Candidate_State.Candidate := null;
   end Delete;
   --  Transfer the case's candidate into the observed output tree.
end Bst_Delete;

with Ada.Command_Line;
with Ada.Exceptions;
with Ada.Text_IO;
with Bst_Delete; use Bst_Delete;
with Candidate_State;
with Judge_IO;
procedure Judge is
   pragma Unevaluated_Use_Of_Old (Allow);
   use type Sets.Set;

   function Read_Tree return Tree;
   --  Build an owned tree from a framed preorder traversal.

   function Read_Tree return Tree is
      Marker : constant String := Ada.Text_IO.Get_Line;
      --  Empty or node marker at the current traversal position.
   begin
      if Marker = "E" then
         return null;
      elsif Marker = "N" then
         declare
            Value : constant U64 := U64'Value (Ada.Text_IO.Get_Line);
            --  Value at the current node.
            Left : constant Tree := Read_Tree;
            --  Left subtree read before the right subtree.
            Right : constant Tree := Read_Tree;
            --  Right subtree completing this node.
         begin
            return new Node'(Val => Value, Left => Left, Right => Right);
         end;
      else
         raise Constraint_Error;
      end if;
   end Read_Tree;

   procedure Weak (T : in out Tree; Value : U64)
     with Pre => Is_Bst (T),
       Post => Values (T) =
         (if Sets.Contains (Values (T)'Old, Value)
          then Sets.Remove (Values (T)'Old, Value)
          else Values (T)'Old);
   --  Judge exact deletion membership with unrestricted output ordering.

   procedure Weak (T : in out Tree; Value : U64) is
   begin
      Judge_IO.Entered := True;
      T := Candidate_State.Candidate;
      Candidate_State.Candidate := null;
   end Weak;

   Control : constant Boolean := Ada.Command_Line.Argument_Count > 0
     and then Ada.Command_Line.Argument (1) = "control";
   --  Whether this action judges the weakened contract.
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
               Value : constant U64 := U64'Value (Ada.Text_IO.Get_Line);
               --  Value to remove from the input set.
               T : Tree := Read_Tree;
               --  Owned input tree passed to the original contract.
            begin
               Candidate_State.Candidate := Read_Tree;
               begin
                  if Control then
                     Weak (T, Value);
                  else
                     Delete (T, Value);
                  end if;
                  Ada.Text_IO.Put_Line ("VERDICT " & Id & " true true");
               exception
                  when E : others =>
                     Ada.Text_IO.Put_Line
                       ("VERDICT " & Id & " " & Judge_IO.Failure
                          (E, (if Control then "judge.adb" else "bst_delete.ads")));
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
--  Judge a candidate tree with the original or weakened deletion contract.
