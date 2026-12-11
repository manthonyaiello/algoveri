with Ternarysearchtree_Insert;
package Candidate_State is
   --  Share the constructed candidate with the tested procedure.
   Candidate : Ternarysearchtree_Insert.Tree := null;
   --  Owned output transferred by the judge body.
end Candidate_State;

with Candidate_State;
with Judge_IO;
package body Ternarysearchtree_Insert is
   procedure Insert (T : in out Tree; Key : Keys.Sequence) is
   begin
      Judge_IO.Entered := True;
      T := Candidate_State.Candidate;
      Candidate_State.Candidate := null;
   end Insert;
   --  Transfer the candidate into the contract's output parameter.
end Ternarysearchtree_Insert;

with Ada.Command_Line;
with Ada.Exceptions;
with Ada.Text_IO;
with SPARK.Big_Integers; use SPARK.Big_Integers;
with Ternarysearchtree_Insert; use Ternarysearchtree_Insert;
with Candidate_State;
with Judge_IO;
procedure Judge is
   pragma Unevaluated_Use_Of_Old (Allow);
   use type Sets.Set;

   function Read_Tree return Tree;
   --  Build an independently owned tree from its framed traversal.

   function Read_Tree return Tree is
      Marker : constant String := Ada.Text_IO.Get_Line;
      --  Empty or present-node marker.
   begin
      if Marker = "E" then
         return null;
      elsif Marker = "N" then
         declare
            Value : constant Byte := Byte'Value (Ada.Text_IO.Get_Line);
            --  Character stored at the node.
            Is_End : constant Boolean := Boolean'Value (Ada.Text_IO.Get_Line);
            --  Whether this character terminates a represented key.
            Left : constant Tree := Read_Tree;
            --  Alternatives with smaller first characters.
            Mid : constant Tree := Read_Tree;
            --  Suffix subtree following this character.
            Right : constant Tree := Read_Tree;
            --  Alternatives with larger first characters.
         begin
            return new Node'(Value, Is_End, Left, Mid, Right);
         end;
      else
         raise Constraint_Error;
      end if;
   end Read_Tree;

   function Read_Key return Keys.Sequence;
   --  Decode a finite byte sequence with its explicit length.

   function Read_Key return Keys.Sequence is
      Length : constant Natural := Natural'Value (Ada.Text_IO.Get_Line);
      --  Number of serialized characters.
      Result : Keys.Sequence := Keys.Empty_Sequence;
      --  Prefix constructed so far.
   begin
      for I in 1 .. Length loop
         Result := Keys.Add (Result, Byte'Value (Ada.Text_IO.Get_Line));
      end loop;
      return Result;
   end Read_Key;

   procedure Weak (T : in out Tree; Key : Keys.Sequence)
     with Pre => Optional_Well_Formed (T) and then Keys.Length (Key) > 0,
       Post => T /= null and then not Is_Empty (T)
         and then View (T) = Include (View (T)'Old, Key);
   --  Judge exact insertion membership with unrestricted output validity.

   procedure Weak (T : in out Tree; Key : Keys.Sequence) is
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
     ("BOUNDS Byte " & Byte'Image (Byte'First) & " " & Byte'Image (Byte'Last));
   if not Ada.Text_IO.End_Of_File then
      declare
         Id : constant String := Ada.Text_IO.Get_Line;
         --  Stable case identifier.
      begin
         Judge_IO.Entered := False;
         begin
            declare
               Key : constant Keys.Sequence := Read_Key;
               --  Byte sequence to include in the result.
               T : Tree := Read_Tree;
               --  Owned input passed to the original declaration.
            begin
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
                          (E, (if Control then "judge.adb" else "ternarysearchtree_insert.ads")));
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
--  Judge original or weakened insertion contracts against a candidate tree.
