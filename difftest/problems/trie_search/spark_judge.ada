package Candidate_State is
   --  Transfer the candidate into the tested search procedure.
   Candidate : Boolean := False;
   --  Boolean output selected by the current case.
end Candidate_State;

with Candidate_State;
with Judge_IO;
package body Trie_Search is
   procedure Search
     (T : access constant Node; Key : Keys.Sequence; Result : out Boolean) is
   begin
      Judge_IO.Entered := True;
      Result := Candidate_State.Candidate;
   end Search;
   --  Return the candidate for evaluation by the membership contract.
end Trie_Search;

with Ada.Command_Line;
with Ada.Exceptions;
with Ada.Text_IO;
with Candidate_State;
with Judge_IO;
with Trie_Search; use Trie_Search;
procedure Judge is
   pragma Unevaluated_Use_Of_Old (Allow);

   function Read_Tree return Tree;
   --  Construct independent owned nodes from sparse occupied child positions.

   function Read_Tree return Tree is
      Marker : constant String := Ada.Text_IO.Get_Line;
      --  Empty or present subtree marker.
   begin
      if Marker = "E" then
         return null;
      elsif Marker = "N" then
         declare
            Terminal : constant Boolean := Boolean'Value (Ada.Text_IO.Get_Line);
            --  Terminal marker of this node.
            Count : constant Natural := Natural'Value (Ada.Text_IO.Get_Line);
            --  Number of present children in the wire encoding.
            T : constant Tree := new Node'(Is_End => Terminal, Children => (others => null));
            --  Owned node populated in byte order.
         begin
            for I in 1 .. Count loop
               declare
                  Position : constant Byte := Byte'Value (Ada.Text_IO.Get_Line);
                  --  Alphabet position of the next present child.
               begin
                  T.Children (Position) := Read_Tree;
               end;
            end loop;
            return T;
         end;
      else
         raise Constraint_Error;
      end if;
   end Read_Tree;

   procedure Weak
     (T : access constant Node; Key : Keys.Sequence; Result : out Boolean)
     with Pre => Opt_Well_Formed (T), Post => True;
   --  Retain structural validity while allowing either Boolean output.

   procedure Weak
     (T : access constant Node; Key : Keys.Sequence; Result : out Boolean) is
   begin
      Judge_IO.Entered := True;
      Result := Candidate_State.Candidate;
   end Weak;

   Control : constant Boolean := Ada.Command_Line.Argument_Count > 0
     and then Ada.Command_Line.Argument (1) = "control";
   --  Select the weakened membership contract.
begin
   Ada.Text_IO.Put_Line ("BOUNDS Byte " & Byte'Image (Byte'First) & " " & Byte'Image (Byte'Last)
     & " Child_Count " & Natural'Image (Child_Array'Length) & " " & Natural'Image (Child_Array'Length));
   if not Ada.Text_IO.End_Of_File then
      declare
         Id : constant String := Ada.Text_IO.Get_Line;
         --  Stable case identifier.
      begin
         Judge_IO.Entered := False;
         begin
            declare
               Length : constant Natural := Natural'Value (Ada.Text_IO.Get_Line);
               --  Number of key bytes to consume.
               Key : Keys.Sequence := Keys.Empty_Sequence;
               --  Functional key sequence preserving byte order.
            begin
               for I in 1 .. Length loop
                  Key := Keys.Add (Key, Byte'Value (Ada.Text_IO.Get_Line));
               end loop;
               declare
                  T : Tree := Read_Tree;
                  --  Owned input passed to the original precondition.
                  Result : Boolean;
                  --  Candidate output checked by the original postcondition.
               begin
                  Candidate_State.Candidate := Boolean'Value (Ada.Text_IO.Get_Line);
                  begin
                     if Control then
                        Weak (T, Key, Result);
                     else
                        Search (T, Key, Result);
                     end if;
                     Ada.Text_IO.Put_Line ("VERDICT " & Id & " true true");
                  exception
                     when E : others =>
                        Ada.Text_IO.Put_Line ("VERDICT " & Id & " " & Judge_IO.Failure
                          (E, (if Control then "judge.adb" else "trie_search.ads")));
                  end;
               end;
            end;
         exception
            when E : others =>
               Ada.Text_IO.Put_Line ("VERDICT " & Id & " error " & Ada.Exceptions.Exception_Name (E));
         end;
      end;
   end if;
end Judge;
--  Evaluate original and weakened trie-search contracts on one candidate.
