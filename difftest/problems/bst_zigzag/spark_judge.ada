with Bst_Zigzag;
package Candidate_State is
   Candidate : Bst_Zigzag.Tree := null;
   --  Owned candidate transferred into the observed output.
end Candidate_State;
--  Share the independently constructed candidate with the tested procedure.

with Candidate_State;
with Judge_IO;
package body Bst_Zigzag is
   procedure Zig_Zag (T : in out Tree) is
   begin
      Judge_IO.Entered := True;
      T := Candidate_State.Candidate;
      Candidate_State.Candidate := null;
   end Zig_Zag;
   --  Transfer the case's candidate to the contract's output parameter.
end Bst_Zigzag;

with Ada.Command_Line;
with Ada.Exceptions;
with Ada.Text_IO;
with Bst_Zigzag; use Bst_Zigzag;
with Candidate_State;
with Judge_IO;
procedure Judge is
   pragma Unevaluated_Use_Of_Old (Allow);
   use type Sets.Set;

   function Read_Tree return Tree;
   --  Build an owned tree from a framed preorder traversal.

   function Read_Tree return Tree is
      Marker : constant String := Ada.Text_IO.Get_Line;
      --  Empty-child or node marker at the current traversal position.
   begin
      if Marker = "E" then
         return null;
      elsif Marker = "N" then
         declare
            Value : constant U64 := U64'Value (Ada.Text_IO.Get_Line);
            --  Value stored at this node.
            Left : constant Tree := Read_Tree;
            --  Left subtree consumed before the right subtree.
            Right : constant Tree := Read_Tree;
            --  Right subtree completing this node.
         begin
            return new Node'(Val => Value, Left => Left, Right => Right);
         end;
      else
         raise Constraint_Error;
      end if;
   end Read_Tree;

   procedure Weak (T : in out Tree)
     with Pre => T /= null and then T.Left /= null
         and then T.Left.Right /= null and then Is_Bst (T),
       Post => T /= null and then Is_Bst (T)
         and then Values (T) = Values (T)'Old;
   --  Judge output ordering and membership with unrestricted root selection.

   procedure Weak (T : in out Tree) is
   begin
      Judge_IO.Entered := True;
      T := Candidate_State.Candidate;
      Candidate_State.Candidate := null;
   end Weak;

   Control : constant Boolean := Ada.Command_Line.Argument_Count > 0
     and then Ada.Command_Line.Argument (1) = "control";
   --  Whether to judge the weakened contract.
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
               T : Tree := Read_Tree;
               --  Owned input tree passed to the original contract.
            begin
               Candidate_State.Candidate := Read_Tree;
               begin
                  if Control then
                     Weak (T);
                  else
                     Zig_Zag (T);
                  end if;
                  Ada.Text_IO.Put_Line ("VERDICT " & Id & " true true");
               exception
                  when E : others =>
                     Ada.Text_IO.Put_Line
                       ("VERDICT " & Id & " " & Judge_IO.Failure
                          (E, (if Control then "judge.adb" else "bst_zigzag.ads")));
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
--  Judge one candidate tree against the original or weakened rotation contract.
