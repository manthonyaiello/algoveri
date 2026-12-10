package Candidate_State is
   Candidate : Boolean := False;
   --  Boolean candidate supplied to the tested function.
end Candidate_State;

with Candidate_State;
with Judge_IO;
package body Ternarysearchtree_Search is
   function Search (T : access constant Node; Key : Keys.Sequence) return Boolean is
   begin
      Judge_IO.Entered := True;
      return Candidate_State.Candidate;
   end Search;
   --  Return the supplied candidate through the original contract.
end Ternarysearchtree_Search;

with Ada.Command_Line;
with Ada.Exceptions;
with Ada.Text_IO;
with Candidate_State;
with Judge_IO;
with Ternarysearchtree_Search; use Ternarysearchtree_Search;
procedure Judge is
   function Read_Tree return Tree;
   --  Construct an owned tree from its framed preorder representation.

   function Read_Tree return Tree is
      Marker : constant String := Ada.Text_IO.Get_Line;
      --  Empty or present node marker.
   begin
      if Marker = "E" then
         return null;
      elsif Marker = "N" then
         declare
            Value : constant Byte := Byte'Value (Ada.Text_IO.Get_Line);
            --  Character at the present node.
            Terminal : constant Boolean := Boolean'Value (Ada.Text_IO.Get_Line);
            --  Whether this prefix terminates a key.
            Left : constant Tree := Read_Tree;
            --  Sibling subtree with smaller heads.
            Mid : constant Tree := Read_Tree;
            --  Subtree representing suffixes of this prefix.
            Right : constant Tree := Read_Tree;
            --  Sibling subtree with larger heads.
         begin
            return new Node'(Val => Value, Is_End => Terminal,
                             Left => Left, Mid => Mid, Right => Right);
         end;
      else
         raise Constraint_Error;
      end if;
   end Read_Tree;

   function Weak (T : access constant Node; Key : Keys.Sequence) return Boolean
     with Pre => Optional_Well_Formed (T),
       Post => (if Contains (T, Key) then Weak'Result);
   --  Retain positive membership while accepting either result for absent keys.

   function Weak (T : access constant Node; Key : Keys.Sequence) return Boolean is
   begin
      Judge_IO.Entered := True;
      return Candidate_State.Candidate;
   end Weak;

   Control : constant Boolean := Ada.Command_Line.Argument_Count > 0
     and then Ada.Command_Line.Argument (1) = "control";
   --  Whether this invocation judges the weakened contract.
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
               T : constant Tree := Read_Tree;
               --  Owned input tree.
               Count : constant Natural := Natural'Value (Ada.Text_IO.Get_Line);
               --  Number of key characters in this case.
               Key : Keys.Sequence;
               --  Unbounded sequence constructed from the supplied key.
               Result : Boolean;
               --  Observed return value of the contract call.
            begin
               for I in 1 .. Count loop
                  Key := Keys.Add (Key, Byte'Value (Ada.Text_IO.Get_Line));
               end loop;
               Candidate_State.Candidate := Boolean'Value (Ada.Text_IO.Get_Line);
               begin
                  if Control then
                     Result := Weak (T, Key);
                  else
                     Result := Search (T, Key);
                  end if;
                  Ada.Text_IO.Put_Line ("VERDICT " & Id & " true true");
               exception
                  when E : others =>
                     Ada.Text_IO.Put_Line
                       ("VERDICT " & Id & " " & Judge_IO.Failure
                          (E, (if Control then "judge.adb"
                               else "ternarysearchtree_search.ads")));
               end;
            end;
         exception
            when E : others =>
               Ada.Text_IO.Put_Line
                 ("VERDICT " & Id & " error " & Ada.Exceptions.Exception_Name (E));
         end;
      end;
   end if;
end Judge;
--  Judge a Boolean candidate using the original or weakened search contract.
