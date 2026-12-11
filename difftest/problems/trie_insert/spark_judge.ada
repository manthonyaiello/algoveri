with Trie_Insert;
package Candidate_State is
   --  Share the owned output with the candidate-transfer body.
   Candidate : Trie_Insert.Tree := null;
   --  Candidate consumed by the judged procedure.
end Candidate_State;

with Candidate_State;
with Judge_IO;
package body Trie_Insert is
   procedure Insert (T : in out Tree; Key : Keys.Sequence) is
   begin
      Judge_IO.Entered := True;
      T := Candidate_State.Candidate;
      Candidate_State.Candidate := null;
   end Insert;
   --  Transfer the supplied candidate under the original contract.
end Trie_Insert;

with Ada.Command_Line;
with Ada.Exceptions;
with Ada.Text_IO;
with Trie_Insert; use Trie_Insert;
with Candidate_State;
with Judge_IO;
procedure Judge is
   pragma Unevaluated_Use_Of_Old (Allow);

   function Read_Tree return Tree;
   --  Read a sparse encoding into a full owned child array.

   function Read_Tree return Tree is
      Marker : constant String := Ada.Text_IO.Get_Line;
      --  Presence marker for the next subtree.
   begin
      if Marker = "E" then
         return null;
      elsif Marker = "N" then
         declare
            Terminal : constant Boolean := Boolean'Value (Ada.Text_IO.Get_Line);
            --  Terminal flag of the current node.
            Count : constant Natural := Natural'Value (Ada.Text_IO.Get_Line);
            --  Number of present children in the wire encoding.
            T : constant Tree := new Node'(Is_End => Terminal, Children => (others => null));
            --  Owned node populated in ascending byte order.
         begin
            for I in 1 .. Count loop
               declare
                  B : constant Byte := Byte'Value (Ada.Text_IO.Get_Line);
                  --  Byte selecting this child.
               begin
                  T.Children (B) := Read_Tree;
               end;
            end loop;
            return T;
         end;
      else
         raise Constraint_Error;
      end if;
   end Read_Tree;

   procedure Weak (T : in out Tree; Key : Keys.Sequence)
     with Pre => Opt_Well_Formed (T),
       Post => T /= null and then Well_Formed (T) and then not Is_Empty (T);
   --  Judge output validity and nonemptiness with unrestricted key membership.

   procedure Weak (T : in out Tree; Key : Keys.Sequence) is
   begin
      Judge_IO.Entered := True;
      T := Candidate_State.Candidate;
      Candidate_State.Candidate := null;
   end Weak;

   Control : constant Boolean := Ada.Command_Line.Argument_Count > 0
     and then Ada.Command_Line.Argument (1) = "control";
   --  Whether to apply the weakened contract.
begin
   Ada.Text_IO.Put_Line
     ("BOUNDS Byte " & Byte'Image (Byte'First) & " " & Byte'Image (Byte'Last)
      & " Child_Count " & Natural'Image (Child_Array'Length)
      & " " & Natural'Image (Child_Array'Length));
   if not Ada.Text_IO.End_Of_File then
      declare
         Id : constant String := Ada.Text_IO.Get_Line;
         --  Stable case identifier.
      begin
         Judge_IO.Entered := False;
         begin
            declare
               Count : constant Natural := Natural'Value (Ada.Text_IO.Get_Line);
               --  Number of bytes in the unbounded sequence.
               Key : Keys.Sequence := Keys.Empty_Sequence;
               --  Input key assembled in sequence order.
               T : Tree;
               --  Independent owned input tree.
            begin
               for I in 1 .. Count loop
                  Key := Keys.Add (Key, Byte'Value (Ada.Text_IO.Get_Line));
               end loop;
               T := Read_Tree;
               Candidate_State.Candidate := Read_Tree;
               begin
                  if Control then
                     Weak (T, Key);
                  else
                     Insert (T, Key);
                  end if;
                  Ada.Text_IO.Put_Line ("VERDICT " & Id & " true true");
               exception
                  when E : others =>
                     Ada.Text_IO.Put_Line
                       ("VERDICT " & Id & " " & Judge_IO.Failure
                          (E, (if Control then "judge.adb" else "trie_insert.ads")));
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
--  Judge the supplied candidate against the original or weakened contract.
