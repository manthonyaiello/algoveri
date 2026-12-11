with Ternarysearchtree_Delete;
package Candidate_State is
   --  Share the owned candidate with the tested procedure.
   Candidate : Ternarysearchtree_Delete.Tree := null;
   --  Candidate transferred into the observed output.
end Candidate_State;

with Candidate_State;
with Judge_IO;
package body Ternarysearchtree_Delete is
   procedure Delete (T : in out Tree; Key : Keys.Sequence) is
   begin
      Judge_IO.Entered := True;
      T := Candidate_State.Candidate;
      Candidate_State.Candidate := null;
   end Delete;
   --  Transfer the candidate tree into the original contract's output.
end Ternarysearchtree_Delete;

with Ada.Command_Line;
with Ada.Exceptions;
with Ada.Text_IO;
with Ternarysearchtree_Delete; use Ternarysearchtree_Delete;
with Candidate_State;
with Judge_IO;
procedure Judge is
   pragma Unevaluated_Use_Of_Old (Allow);
   use type Sets.Set;

   function Read_Tree return Tree;
   --  Read a framed preorder traversal with three owned children per node.

   function Read_Tree return Tree is
      Marker : constant String := Ada.Text_IO.Get_Line;
      --  Empty or node marker.
   begin
      if Marker = "E" then
         return null;
      elsif Marker = "N" then
         declare
            Value : constant Byte := Byte'Value (Ada.Text_IO.Get_Line);
            --  Stored character.
            Is_End : constant Boolean := Boolean'Value (Ada.Text_IO.Get_Line);
            --  Terminal marker for the current prefix.
            Left : constant Tree := Read_Tree;
            --  Smaller first-character alternatives.
            Mid : constant Tree := Read_Tree;
            --  Suffix subtree.
            Right : constant Tree := Read_Tree;
            --  Larger first-character alternatives.
         begin
            return new Node'(Val => Value, Is_End => Is_End,
                             Left => Left, Mid => Mid, Right => Right);
         end;
      else
         raise Constraint_Error;
      end if;
   end Read_Tree;

   procedure Weak (T : in out Tree; Key : Keys.Sequence)
     with Pre => Optional_Well_Formed (T),
       Post => View (T) =
         (if Sets.Contains (View (T)'Old, Key)
          then Sets.Remove (View (T)'Old, Key) else View (T)'Old);
   --  Judge exact deletion membership with unrestricted candidate validity.

   procedure Weak (T : in out Tree; Key : Keys.Sequence) is
   begin
      Judge_IO.Entered := True;
      T := Candidate_State.Candidate;
      Candidate_State.Candidate := null;
   end Weak;

   Control : constant Boolean := Ada.Command_Line.Argument_Count > 0
     and then Ada.Command_Line.Argument (1) = "control";
   --  Whether to use the weakened contract.
begin
   Ada.Text_IO.Put_Line
     ("BOUNDS Byte " & Byte'Image (Byte'First) & " " & Byte'Image (Byte'Last));
   if not Ada.Text_IO.End_Of_File then
      declare
         Id : constant String := Ada.Text_IO.Get_Line;
         --  Stable case identifier.
      begin
         Judge_IO.Entered := False;
         begin
            declare
               Length : constant Natural := Natural'Value (Ada.Text_IO.Get_Line);
               --  Number of deletion-key characters.
               Key : Keys.Sequence := Keys.Empty_Sequence;
               --  Deletion key in the original functional sequence type.
               T : Tree;
               --  Owned input tree passed to the original contract.
            begin
               for I in 1 .. Length loop
                  Key := Keys.Add (Key, Byte'Value (Ada.Text_IO.Get_Line));
               end loop;
               T := Read_Tree;
               Candidate_State.Candidate := Read_Tree;
               begin
                  if Control then
                     Weak (T, Key);
                  else
                     Delete (T, Key);
                  end if;
                  Ada.Text_IO.Put_Line ("VERDICT " & Id & " true true");
               exception
                  when E : others =>
                     Ada.Text_IO.Put_Line
                       ("VERDICT " & Id & " " & Judge_IO.Failure
                          (E, (if Control then "judge.adb" else "ternarysearchtree_delete.ads")));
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
--  Judge one candidate using the original or weakened deletion contract.
