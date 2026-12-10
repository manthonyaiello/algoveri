with Llrbt_Flipcolor;
package Candidate_State is
   --  Share the constructed candidate with the tested procedure.
   Candidate : Llrbt_Flipcolor.Tree := null;
   --  Owned candidate transferred by the contract judge body.
end Candidate_State;

with Candidate_State;
with Judge_IO;
package body Llrbt_Flipcolor is
   procedure Flip_Colors (T : in out Tree) is
   begin
      Judge_IO.Entered := True;
      T := Candidate_State.Candidate;
      Candidate_State.Candidate := null;
   end Flip_Colors;
   --  Transfer the case's candidate into the observed output tree.
end Llrbt_Flipcolor;

with Ada.Command_Line;
with Ada.Exceptions;
with Ada.Text_IO;
with Llrbt_Flipcolor; use Llrbt_Flipcolor;
with Candidate_State;
with Judge_IO;
procedure Judge is
   pragma Unevaluated_Use_Of_Old (Allow);
   use type Sets.Set;

   function Read_Tree return Tree;
   --  Build an owned colored tree from a framed preorder traversal.

   function Read_Tree return Tree is
      Marker : constant String := Ada.Text_IO.Get_Line;
      --  Empty or node marker at the current traversal position.
   begin
      if Marker = "E" then
         return null;
      elsif Marker = "N" then
         declare
            Value : constant U64 := U64'Value (Ada.Text_IO.Get_Line);
            --  Value stored at this node.
            Red : constant Boolean := Boolean'Value (Ada.Text_IO.Get_Line);
            --  Whether the stored color is red.
            Left : constant Tree := Read_Tree;
            --  Left subtree read before the right subtree.
            Right : constant Tree := Read_Tree;
            --  Right subtree completing this node.
         begin
            return new Node'(Val => Value, Is_Red => Red, Left => Left, Right => Right);
         end;
      else
         raise Constraint_Error;
      end if;
   end Read_Tree;

   procedure Weak (T : in out Tree)
     with Pre => T /= null and then T.Left /= null and then T.Right /= null
       and then T.Is_Red /= T.Left.Is_Red
       and then T.Left.Is_Red = T.Right.Is_Red
       and then Is_Bst (T),
       Post => T /= null
         and then Values (T) = Values (T)'Old
         and then Is_Bst (T)
         and then T.Left /= null and then T.Right /= null
         and then T.Is_Red /= T.Is_Red'Old
         and then T.Left.Is_Red /= T.Left.Is_Red'Old
         and then T.Right.Is_Red /= T.Right.Is_Red'Old;
   --  Judge value preservation, ordering and color changes.

   procedure Weak (T : in out Tree) is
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
               T : Tree := Read_Tree;
               --  Owned input tree passed to the original contract.
            begin
               Candidate_State.Candidate := Read_Tree;
               begin
                  if Control then
                     Weak (T);
                  else
                     Flip_Colors (T);
                  end if;
                  Ada.Text_IO.Put_Line ("VERDICT " & Id & " true true");
               exception
                  when E : others =>
                     Ada.Text_IO.Put_Line
                       ("VERDICT " & Id & " " & Judge_IO.Failure
                          (E, (if Control then "judge.adb" else "llrbt_flipcolor.ads")));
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
--  Judge a candidate tree with the original or weakened color-flipping contract.
