with Lca;
package Candidate_State is
   --  Share the optional candidate with the tested function.
   Candidate : Lca.Optional_Value;
   --  Value returned by the judge-side body.
end Candidate_State;

with Candidate_State;
with Judge_IO;
package body Lca is
   function Lowest_Common_Ancestor
     (Root : access constant Node; P, Q : U64) return Optional_Value is
   begin
      Judge_IO.Entered := True;
      return Candidate_State.Candidate;
   end Lowest_Common_Ancestor;
   --  Return the case's optional candidate for contract evaluation.
end Lca;

with Ada.Command_Line;
with Ada.Exceptions;
with Ada.Text_IO;
with Lca; use Lca;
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
            --  Current node label.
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

   function Read_Candidate return Optional_Value;
   --  Decode presence and the optional ancestor label.

   function Read_Candidate return Optional_Value is
      Marker : constant String := Ada.Text_IO.Get_Line;
      --  Presence marker for the candidate.
   begin
      if Marker = "E" then
         return (Present => False);
      elsif Marker = "N" then
         return (Present => True, Value => U64'Value (Ada.Text_IO.Get_Line));
      else
         raise Constraint_Error;
      end if;
   end Read_Candidate;

   function Weak (Root : access constant Node; P, Q : U64) return Optional_Value
     with Pre => Contains (Root, P) and then Contains (Root, Q) and then Distinct (Root),
       Post => Weak'Result.Present
         and then Is_Common_Ancestor (Root, Weak'Result.Value, P, Q);
   --  Judge result presence and common ancestry with unrestricted depth.

   function Weak (Root : access constant Node; P, Q : U64) return Optional_Value is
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
               P : constant U64 := U64'Value (Ada.Text_IO.Get_Line);
               --  First target label.
               Q : constant U64 := U64'Value (Ada.Text_IO.Get_Line);
               --  Second target label.
               Root : constant Tree := Read_Tree;
               --  Owned input tree retaining its supplied shape.
               Result : Optional_Value;
               --  Returned candidate judged by the selected contract.
            begin
               Candidate_State.Candidate := Read_Candidate;
               begin
                  if Control then
                     Result := Weak (Root, P, Q);
                  else
                     Result := Lowest_Common_Ancestor (Root, P, Q);
                  end if;
                  Ada.Text_IO.Put_Line ("VERDICT " & Id & " true true");
               exception
                  when E : others =>
                     Ada.Text_IO.Put_Line
                       ("VERDICT " & Id & " " & Judge_IO.Failure
                          (E, (if Control then "judge.adb" else "lca.ads")));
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
--  Judge an optional ancestor with the original or weakened contract.
