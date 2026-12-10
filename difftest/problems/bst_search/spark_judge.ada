package Candidate_State is
   --  Share the Boolean candidate with the tested function.
   Candidate : Boolean := False;
   --  Candidate returned by the contract judge body.
end Candidate_State;

with Candidate_State;
with Judge_IO;
package body Bst_Search is
   function Search (T : access constant Node; Value : U64) return Boolean is
   begin
      Judge_IO.Entered := True;
      return Candidate_State.Candidate;
   end Search;
   --  Return the case's candidate under the original contract.
end Bst_Search;

with Ada.Command_Line;
with Ada.Exceptions;
with Ada.Text_IO;
with Bst_Search; use Bst_Search;
with Candidate_State;
with Judge_IO;
procedure Judge is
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
            --  Stored value at the current node.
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

   function Weak (T : access constant Node; Value : U64) return Boolean
     with Pre => Is_Bst (T),
       Post => (if Weak'Result then Sets.Contains (Values (T), Value));
   --  Require membership only for a positive candidate.

   function Weak (T : access constant Node; Value : U64) return Boolean is
   begin
      Judge_IO.Entered := True;
      return Candidate_State.Candidate;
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
               --  Membership query value.
               T : constant Tree := Read_Tree;
               --  Owned input tree passed to the original contract.
            begin
               Candidate_State.Candidate := Boolean'Value (Ada.Text_IO.Get_Line);
               begin
                  declare
                     Result : constant Boolean :=
                       (if Control then Weak (T, Value) else Search (T, Value));
                     --  Candidate evaluated through the selected contract.
                  begin
                     Ada.Text_IO.Put_Line ("VERDICT " & Id & " true true");
                  end;
               exception
                  when E : others =>
                     Ada.Text_IO.Put_Line
                       ("VERDICT " & Id & " " & Judge_IO.Failure
                          (E, (if Control then "judge.adb" else "bst_search.ads")));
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
--  Judge a Boolean candidate under the original or weakened search contract.
