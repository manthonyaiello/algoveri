with Trie_Delete;
package Candidate_State is
   --  Transfer ownership of the case's output to the contract body.
   Candidate : Trie_Delete.Tree := null;
   --  Candidate trie awaiting transfer.
end Candidate_State;

with Candidate_State;
with Judge_IO;
package body Trie_Delete is
   procedure Delete (T : in out Tree; Key : Keys.Sequence) is
   begin
      Judge_IO.Entered := True;
      T := Candidate_State.Candidate;
      Candidate_State.Candidate := null;
   end Delete;
   --  Set the output to the independently allocated candidate trie.
end Trie_Delete;

with Ada.Command_Line;
with Ada.Exceptions;
with Ada.Text_IO;
with Trie_Delete; use Trie_Delete;
with Candidate_State;
with Judge_IO;
procedure Judge is
   pragma Unevaluated_Use_Of_Old (Allow);
   use type Key_Sets.Set;

   subtype Child_Count is Natural range 256 .. 256;
   --  Length represented by the original fixed child array.

   function Read_Tree return Tree;
   --  Allocate an owned trie from terminal markers and sparse child slots.

   function Read_Tree return Tree is
      Marker : constant String := Ada.Text_IO.Get_Line;
      --  Optional-node constructor marker.
   begin
      if Marker = "E" then
         return null;
      elsif Marker = "N" then
         declare
            Terminal : constant Boolean := Boolean'Value (Ada.Text_IO.Get_Line);
            --  Terminal marker of this node.
            Length : constant Child_Count := Child_Count'Value (Ada.Text_IO.Get_Line);
            --  Concrete list length represented by the fixed array.
            Count : constant Natural := Natural'Value (Ada.Text_IO.Get_Line);
            --  Number of explicitly supplied child slots.
            T : constant Tree := new Node'(Terminal, (others => null));
            --  Freshly allocated node with absent children.
         begin
            for I in 1 .. Count loop
               declare
                  Slot : constant Byte := Byte'Value (Ada.Text_IO.Get_Line);
                  --  Byte identifying the next owned child.
               begin
                  T.Children (Slot) := Read_Tree;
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
       Post => View (T) =
         (if Key_Sets.Contains (View (T)'Old, Key)
          then Key_Sets.Remove (View (T)'Old, Key) else View (T)'Old);
   --  Judge exact view deletion while permitting unpruned output nodes.

   procedure Weak (T : in out Tree; Key : Keys.Sequence) is
   begin
      Judge_IO.Entered := True;
      T := Candidate_State.Candidate;
      Candidate_State.Candidate := null;
   end Weak;
   --  Transfer the candidate to the weakened contract output.

   Control : constant Boolean := Ada.Command_Line.Argument_Count > 0
     and then Ada.Command_Line.Argument (1) = "control";
   --  Select the weakened output contract.
begin
   Ada.Text_IO.Put_Line
     ("BOUNDS Byte " & Byte'Image (Byte'First) & " " & Byte'Image (Byte'Last)
      & " Child_Count " & Child_Count'Image (Child_Count'First)
      & " " & Child_Count'Image (Child_Count'Last));
   if not Ada.Text_IO.End_Of_File then
      declare
         Id : constant String := Ada.Text_IO.Get_Line;
         --  Stable case identifier.
      begin
         Judge_IO.Entered := False;
         begin
            declare
               Count : constant Natural := Natural'Value (Ada.Text_IO.Get_Line);
               --  Key length in the wire representation.
               Key : Keys.Sequence := Keys.Empty_Sequence;
               --  Original sequence model supplied to the contract.
            begin
               for I in 1 .. Count loop
                  Key := Keys.Add (Key, Byte'Value (Ada.Text_IO.Get_Line));
               end loop;
               declare
                  T : Tree := Read_Tree;
                  --  Independently allocated input trie.
               begin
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
                             (E, (if Control then "judge.adb" else "trie_delete.ads")));
                  end;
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
--  Execute the original or weakened deletion contract on a candidate trie.
