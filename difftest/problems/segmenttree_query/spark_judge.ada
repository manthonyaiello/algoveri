with Segmenttree_Query;
package Candidate_State is
   Candidate : Segmenttree_Query.U64 := 0;
   --  Candidate maximum returned by the judge-side body.
end Candidate_State;

with Candidate_State;
with Judge_IO;
package body Segmenttree_Query is
   function Query (T : access constant Node; QL, QR : U64) return U64 is
   begin
      Judge_IO.Entered := True;
      return Candidate_State.Candidate;
   end Query;
   --  Return the case's candidate for evaluation by the original contract.
end Segmenttree_Query;

with Ada.Command_Line;
with Ada.Exceptions;
with Ada.Text_IO;
with Segmenttree_Query; use Segmenttree_Query;
with Candidate_State;
with Judge_IO;
procedure Judge is
   use type U64;
   function Read_Tree return Tree;
   --  Build an owned tree from the framed preorder input.

   function Read_Tree return Tree is
      Marker : constant String := Ada.Text_IO.Get_Line;
      --  Child presence marker.
   begin
      if Marker = "E" then
         return null;
      elsif Marker = "N" then
         declare
            Value : constant U64 := U64'Value (Ada.Text_IO.Get_Line);
            --  Stored subtree maximum.
            Low : constant U64 := U64'Value (Ada.Text_IO.Get_Line);
            --  Inclusive interval endpoint.
            High : constant U64 := U64'Value (Ada.Text_IO.Get_Line);
            --  Exclusive interval endpoint.
            Left : constant Tree := Read_Tree;
            --  Owned left subtree.
            Right : constant Tree := Read_Tree;
            --  Owned right subtree.
         begin
            return new Node'(Val => Value, Low => Low, High => High,
                             Left => Left, Right => Right);
         end;
      else
         raise Constraint_Error;
      end if;
   end Read_Tree;

   function Weak (T : access constant Node; QL, QR : U64) return U64
     with Pre => Is_Segment_Tree (T)
       and then QL < QR and then T.Low <= QL and then QR <= T.High,
       Post => (for all K in U64 range QL .. QR - 1 =>
         Maps.Get (View (T), K) <= Weak'Result);
   --  Judge domination with unrestricted attainment.

   function Weak (T : access constant Node; QL, QR : U64) return U64 is
   begin
      Judge_IO.Entered := True;
      return Candidate_State.Candidate;
   end Weak;

   Control : constant Boolean := Ada.Command_Line.Argument_Count > 0
     and then Ada.Command_Line.Argument (1) = "control";
   --  Select the weakened control contract.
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
               QL : constant U64 := U64'Value (Ada.Text_IO.Get_Line);
               --  Inclusive query endpoint.
               QR : constant U64 := U64'Value (Ada.Text_IO.Get_Line);
               --  Exclusive query endpoint.
               Candidate : constant U64 := U64'Value (Ada.Text_IO.Get_Line);
               --  Proposed maximum.
               T : constant Tree := Read_Tree;
               --  Input tree judged by the unchanged precondition.
               Result : U64;
               --  Value returned by the tested body.
            begin
               Candidate_State.Candidate := Candidate;
               begin
                  Result := (if Control then Weak (T, QL, QR) else Query (T, QL, QR));
                  Ada.Text_IO.Put_Line ("VERDICT " & Id & " true true");
               exception
                  when E : others =>
                     Ada.Text_IO.Put_Line
                       ("VERDICT " & Id & " " & Judge_IO.Failure
                         (E, (if Control then "judge.adb" else "segmenttree_query.ads")));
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
--  Judge candidate interval maxima with the original or weakened contract.
