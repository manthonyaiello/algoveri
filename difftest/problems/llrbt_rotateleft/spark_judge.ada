with Llrbt_Rotateleft;
package Candidate_State is
   Candidate : Llrbt_Rotateleft.Tree := null;
   --  Owned candidate transferred into the tested output.
end Candidate_State;
--  Share the independently constructed candidate with the contract body.

with Candidate_State;
with Judge_IO;
package body Llrbt_Rotateleft is
   procedure Fixup_Rotate_Left (T : in out Tree) is
   begin
      Judge_IO.Entered := True;
      T := Candidate_State.Candidate;
      Candidate_State.Candidate := null;
   end Fixup_Rotate_Left;
   --  Transfer the case's candidate into the observed output tree.
end Llrbt_Rotateleft;
--  Execute the original declaration's contracts on the supplied candidate.

with Ada.Command_Line;
with Ada.Exceptions;
with Ada.Text_IO;
with Llrbt_Rotateleft; use Llrbt_Rotateleft;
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
            Color : constant String := Ada.Text_IO.Get_Line;
            --  R or B color of the current node.
            Value : constant U64 := U64'Value (Ada.Text_IO.Get_Line);
            --  Value stored at the current node.
            Left : constant Tree := Read_Tree;
            --  Independently allocated left subtree.
            Right : constant Tree := Read_Tree;
            --  Independently allocated right subtree.
         begin
            if Color /= "R" and then Color /= "B" then
               raise Constraint_Error;
            end if;
            return new Node'(Val => Value, Is_Red => Color = "R", Left => Left, Right => Right);
         end;
      else
         raise Constraint_Error;
      end if;
   end Read_Tree;

   procedure Weak (T : in out Tree)
     with Pre => T /= null and then Is_Bst (T)
         and then T.Right /= null and then T.Right.Is_Red,
       Post => T /= null and then Is_Bst (T)
         and then Values (T) = Values (T)'Old;
   --  Judge value-set preservation and ordering with unrestricted output colors.

   procedure Weak (T : in out Tree) is
   begin
      Judge_IO.Entered := True;
      T := Candidate_State.Candidate;
      Candidate_State.Candidate := null;
   end Weak;

   Control : constant Boolean := Ada.Command_Line.Argument_Count > 0
     and then Ada.Command_Line.Argument (1) = "control";
   --  Whether this invocation judges the weakened contract.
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
               --  Input tree allocated independently of the candidate.
            begin
               Candidate_State.Candidate := Read_Tree;
               begin
                  if Control then
                     Weak (T);
                  else
                     Fixup_Rotate_Left (T);
                  end if;
                  Ada.Text_IO.Put_Line ("VERDICT " & Id & " true true");
               exception
                  when E : others =>
                     Ada.Text_IO.Put_Line
                       ("VERDICT " & Id & " " & Judge_IO.Failure
                          (E, (if Control then "judge.adb" else "llrbt_rotateleft.ads")));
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
--  Judge a colored candidate with the original or weakened rotation contract.
