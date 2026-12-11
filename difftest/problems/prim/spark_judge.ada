with Prim;
package Candidate_State is
   Candidate : Prim.Trees.Vector;
   --  Candidate returned by every contract invocation for this case.
end Candidate_State;
--  Share the case's constructed candidate with the original package body.

with Candidate_State;
with Judge_IO;
package body Prim is
   function Prim_MST (Graph : Weighted_Graph) return Trees.Vector is
   begin
      Judge_IO.Entered := True;
      return Candidate_State.Candidate;
   end Prim_MST;
   --  Return the supplied candidate through the unchanged contract.

   function Witness_Graph_Path
     (Graph : Weighted_Graph; U, V : Usize) return Paths.Sequence is
   begin
      raise Program_Error;
      return Paths.Empty_Sequence;
   end Witness_Graph_Path;
   --  Provide the package's graph-path declaration with an exception body.

   function Witness_Tree_Path
     (Graph : Weighted_Graph; Tree : Trees.Vector; U, V : Usize)
      return Paths.Sequence is
   begin
      raise Program_Error;
      return Paths.Empty_Sequence;
   end Witness_Tree_Path;
   --  Provide the package's tree-path declaration with an exception body.

   procedure Lemma_Minimum (Graph : Weighted_Graph; Other : Trees.Vector) is
   begin
      null;
   end Lemma_Minimum;
   --  Judge the minimum-weight postcondition for the supplied comparison tree.
end Prim;

with Ada.Command_Line;
with Ada.Exceptions;
with Ada.Text_IO;
with Candidate_State;
with Judge_IO;
with Prim; use Prim;
procedure Judge is
   function Read_Graph return Weighted_Graph;
   --  Read row counts and each stored neighbor in order.

   function Read_Graph return Weighted_Graph is
      G : Weighted_Graph;
      --  Accumulated adjacency rows.
      Count : constant Natural := Natural'Value (Ada.Text_IO.Get_Line);
      --  Number of vertices in this graph.
   begin
      for U in 1 .. Count loop
         declare
            Row : Neighbors.Vector;
            --  Entries in this adjacency row.
            Degree : constant Natural := Natural'Value (Ada.Text_IO.Get_Line);
            --  Number of stored entries in this row.
         begin
            for I in 1 .. Degree loop
               declare
                  V : constant Usize := Usize'Value (Ada.Text_IO.Get_Line);
                  --  Zero-based target vertex.
                  W : constant I64 := I64'Value (Ada.Text_IO.Get_Line);
                  --  Stored edge weight.
               begin
                  Neighbors.Append (Row, Neighbor'(Target => V, Weight => W));
               end;
            end loop;
            Adjacencies.Append (G.Adj, Row);
         end;
      end loop;
      return G;
   end Read_Graph;

   function Read_Tree return Trees.Vector;
   --  Read an ordered list of oriented weighted edges.

   function Read_Tree return Trees.Vector is
      T : Trees.Vector;
      --  Accumulated candidate edges.
      Count : constant Natural := Natural'Value (Ada.Text_IO.Get_Line);
      --  Number of candidate edges.
   begin
      for I in 1 .. Count loop
         declare
            U : constant Usize := Usize'Value (Ada.Text_IO.Get_Line);
            --  Stored source vertex.
            V : constant Usize := Usize'Value (Ada.Text_IO.Get_Line);
            --  Stored destination vertex.
            W : constant I64 := I64'Value (Ada.Text_IO.Get_Line);
            --  Stored edge weight.
         begin
            Trees.Append (T, Edge'(U => U, V => V, Weight => W));
         end;
      end loop;
      return T;
   end Read_Tree;

   procedure Check_Minimum (G : Weighted_Graph) with Ghost;
   --  Invoke the original optimality lemma on every spanning list of N-1 stored edges.

   procedure Check_Minimum (G : Weighted_Graph) is
      Other : Trees.Vector;
      --  Current prefix in the Cartesian enumeration.

      procedure Enumerate (Remaining : Natural);
      --  Extend this prefix by every stored edge, including repeated choices.

      procedure Enumerate (Remaining : Natural) is
      begin
         if Remaining = 0 then
            if Is_Spanning_Tree (G, Other) then
               Lemma_Minimum (G, Other);
            end if;
         else
            for U in 1 .. Size (G) loop
               for I in 1 .. Out_Degree (G, U) loop
                  declare
                     N : constant Neighbor := Edge_At (G, U, I);
                     --  The next stored-edge choice.
                  begin
                     Trees.Append (Other, Edge'(U => Usize (U - 1),
                       V => N.Target, Weight => N.Weight));
                     Enumerate (Remaining - 1);
                     Trees.Delete_Last (Other);
                  end;
               end loop;
            end loop;
         end if;
      end Enumerate;
   begin
      Enumerate (Size (G) - 1);
   end Check_Minimum;

   function Weak (G : Weighted_Graph) return Trees.Vector
     with Pre => Well_Formed (G) and then Size (G) > 0
       and then Weights_Bounded (G) and then Graph_Is_Connected (G),
       Post => Trees.Last_Index (Weak'Result) = Size (G) - 1
         and then Are_Valid_Edges (G, Weak'Result);
   --  Judge valid stored edges and length with unrestricted connectivity and weight.

   function Weak (G : Weighted_Graph) return Trees.Vector is
   begin
      Judge_IO.Entered := True;
      return Candidate_State.Candidate;
   end Weak;

   Control : constant Boolean := Ada.Command_Line.Argument_Count > 0
     and then Ada.Command_Line.Argument (1) = "control";
   --  Whether to invoke the weakened contract.
begin
   Ada.Text_IO.Put_Line ("BOUNDS Usize " & Usize'Image (Usize'First) & " "
     & Usize'Image (Usize'Last) & " I64 " & I64'Image (I64'First) & " "
     & I64'Image (I64'Last) & " Natural " & Natural'Image (Natural'First) & " "
     & Natural'Image (Natural'Last));
   if not Ada.Text_IO.End_Of_File then
      declare
         Id : constant String := Ada.Text_IO.Get_Line;
         --  Stable case identifier.
      begin
         Judge_IO.Entered := False;
         begin
            declare
               G : constant Weighted_Graph := Read_Graph;
               --  Graph passed to the original input contract.
               Result : Trees.Vector;
               --  Candidate observed through the tested function.
            begin
               Candidate_State.Candidate := Read_Tree;
               begin
                  if Control then
                     Result := Weak (G);
                  else
                     Result := Prim_MST (G);
                     Check_Minimum (G);
                  end if;
                  Ada.Text_IO.Put_Line ("VERDICT " & Id & " true true");
               exception
                  when E : others =>
                     Ada.Text_IO.Put_Line ("VERDICT " & Id & " "
                       & Judge_IO.Failure (E, (if Control then "judge.adb" else "prim.ads")));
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
--  Judge spanning and minimum weight with the unchanged original contracts.
