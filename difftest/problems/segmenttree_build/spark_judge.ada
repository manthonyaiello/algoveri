with Segmenttree_Build;
package Candidate_State is
   --  Share the owned candidate with the contract body.
   Candidate : Segmenttree_Build.Tree := null;
   --  Candidate returned by the next construction call.
end Candidate_State;

with Candidate_State;
with Judge_IO;
package body Segmenttree_Build is
   function Build (L, R : U64) return Tree is
      Result : constant Tree := Candidate_State.Candidate;
      --  Owned tree returned to the original postcondition.
   begin
      Judge_IO.Entered := True;
      Candidate_State.Candidate := null;
      return Result;
   end Build;
   --  Return the supplied candidate under the original contract.
end Segmenttree_Build;

with Ada.Command_Line;
with Ada.Exceptions;
with Ada.Text_IO;
with Segmenttree_Build; use Segmenttree_Build;
with Candidate_State;
with Judge_IO;
procedure Judge is
   use type U64;

   function Read_Tree return Tree;
   --  Decode an owned tree from its framed preorder representation.

   function Read_Tree return Tree is
      Marker : constant String := Ada.Text_IO.Get_Line;
      --  Empty-child or node marker.
   begin
      if Marker = "E" then
         return null;
      elsif Marker = "N" then
         declare
            Value : constant U64 := U64'Value (Ada.Text_IO.Get_Line);
            --  Stored maximum.
            Low : constant U64 := U64'Value (Ada.Text_IO.Get_Line);
            --  Inclusive endpoint.
            High : constant U64 := U64'Value (Ada.Text_IO.Get_Line);
            --  Exclusive endpoint.
            Left : constant Tree := Read_Tree;
            --  Independently owned left child.
            Right : constant Tree := Read_Tree;
            --  Independently owned right child.
         begin
            return new Node'(Value, Low, High, Left, Right);
         end;
      else
         raise Constraint_Error;
      end if;
   end Read_Tree;

   function Weak (L, R : U64) return Tree
     with Pre => L < R,
       Post => Is_Segment_Tree (Weak'Result)
         and then Weak'Result.Low = L and then Weak'Result.High = R;
   --  Require a valid tree with matching endpoints and arbitrary leaf values.

   function Weak (L, R : U64) return Tree is
      Result : constant Tree := Candidate_State.Candidate;
      --  Candidate evaluated by the weakened output contract.
   begin
      Judge_IO.Entered := True;
      Candidate_State.Candidate := null;
      return Result;
   end Weak;

   Control : constant Boolean := Ada.Command_Line.Argument_Count > 0
     and then Ada.Command_Line.Argument (1) = "control";
   --  Whether to evaluate the weakened contract.
begin
   Ada.Text_IO.Put_Line
     ("BOUNDS U64 " & U64'Image (U64'First) & " " & U64'Image (U64'Last));
   if not Ada.Text_IO.End_Of_File then
      declare
         Id : constant String := Ada.Text_IO.Get_Line;
         --  Stable identifier for this candidate.
      begin
         Judge_IO.Entered := False;
         begin
            declare
               L : constant U64 := U64'Value (Ada.Text_IO.Get_Line);
               --  Requested lower endpoint.
               R : constant U64 := U64'Value (Ada.Text_IO.Get_Line);
               --  Requested upper endpoint.
               Result : Tree;
               --  Candidate returned by the tested function.
            begin
               Candidate_State.Candidate := Read_Tree;
               begin
                  if Control then
                     Result := Weak (L, R);
                  else
                     Result := Build (L, R);
                  end if;
                  Ada.Text_IO.Put_Line ("VERDICT " & Id & " true true");
               exception
                  when E : others =>
                     Ada.Text_IO.Put_Line
                       ("VERDICT " & Id & " " & Judge_IO.Failure
                          (E, (if Control then "judge.adb" else "segmenttree_build.ads")));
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
--  Judge construction candidates against original or weakened contracts.
