with Kruskal;
package Candidate_State is
   Edges : Kruskal.Edge_Lists.Sequence;
   --  Proposed selected edge list.
   Path : Kruskal.Paths.Sequence;
   --  Proposed path certificate.
end Candidate_State;
--  Supply result candidates to the unchanged declarations.

with Candidate_State;
with Judge_IO;
package body Kruskal is
   function Kruskal_MST (Graph : Weighted_Graph) return Edge_Lists.Sequence is
   begin
      Judge_IO.Entered := True;
      return Candidate_State.Edges;
   end Kruskal_MST;
   --  Return the selected candidate through the original contract.

   function Witness_Graph_Path
     (Graph : Weighted_Graph; U, V : Usize) return Paths.Sequence is
   begin
      Judge_IO.Entered := True;
      return Candidate_State.Path;
   end Witness_Graph_Path;
   --  Return the directed graph path candidate through the original contract.

   function Witness_Tree_Path
     (Graph : Weighted_Graph; Edges : Edge_Lists.Sequence; U, V : Usize)
     return Paths.Sequence is
   begin
      Judge_IO.Entered := True;
      return Candidate_State.Path;
   end Witness_Tree_Path;
   --  Return the undirected tree path candidate through the original contract.

   procedure Lemma_Optimal
     (Graph : Weighted_Graph; Other : Edge_Lists.Sequence) is
   begin
      null;
   end Lemma_Optimal;
   --  Execute the original optimality postcondition for a competitor.
end Kruskal;

with Ada.Command_Line;
with Ada.Exceptions;
with Ada.Text_IO;
with Candidate_State;
with Judge_IO;
with Kruskal; use Kruskal;
with SPARK.Big_Integers; use SPARK.Big_Integers;
procedure Judge is
   use type Usize;
   Control : constant Boolean := Ada.Command_Line.Argument_Count > 0
     and then Ada.Command_Line.Argument (1) = "control";
   --  Select the weakened optimality and path controls.

   function Read_Edges return Edge_Lists.Sequence is
      Length : constant Index'Base := Index'Base'Value (Ada.Text_IO.Get_Line);
      --  Number of framed edge triples.
      Result : Edge_Lists.Sequence;
      --  Triples assembled in their input order.
   begin
      for I in 1 .. Length loop
         declare
            U : constant Usize := Usize'Value (Ada.Text_IO.Get_Line);
            --  Directed source vertex.
            V : constant Usize := Usize'Value (Ada.Text_IO.Get_Line);
            --  Directed destination vertex.
            W : constant I64 := I64'Value (Ada.Text_IO.Get_Line);
            --  Signed input weight.
         begin
            Result := Edge_Lists.Add (Result, (U, V, W));
         end;
      end loop;
      return Result;
   end Read_Edges;
   --  Read one length-prefixed selected-edge list.

   function Weak_Path (Graph : Weighted_Graph; U, V : Usize; Omit : String)
     return Paths.Sequence
     with Ghost,
       Pre => Well_Formed (Graph) and then Size (Graph) > 0
         and then Weights_Bounded (Graph) and then Graph_Is_Connected (Graph)
         and then U < Size (Graph) and then V < Size (Graph),
       Post => Paths.Length (Weak_Path'Result) > 0
         and then (Omit = "kruskal.graph-path.start" or else Paths.Get (Weak_Path'Result, 1) = U)
         and then (Omit = "kruskal.graph-path.end" or else
           Paths.Get (Weak_Path'Result, Paths.Last (Weak_Path'Result)) = V)
         and then (Omit = "kruskal.graph-path.steps" or else Path_Follows_Graph (Graph, Weak_Path'Result));
   --  Check a directed witness while weakening one named path conjunct.
   --  @param Graph Original directed graph.
   --  @param U Required source vertex.
   --  @param V Required destination vertex.
   --  @param Omit Named endpoint or edge-step conjunct omitted by the control.
   --  @return Supplied path certificate.

   function Weak_Path (Graph : Weighted_Graph; U, V : Usize; Omit : String)
     return Paths.Sequence is
   begin
      Judge_IO.Entered := True;
      return Candidate_State.Path;
   end Weak_Path;

   function Weak_Tree_Path
     (Graph : Weighted_Graph; Edges : Edge_Lists.Sequence; U, V : Usize; Omit : String)
     return Paths.Sequence
     with Ghost,
       Pre => Well_Formed (Graph) and then Weights_Bounded (Graph)
         and then Is_Spanning_Tree (Graph, Edges)
         and then U < Size (Graph) and then V < Size (Graph),
       Post => Paths.Length (Weak_Tree_Path'Result) > 0
         and then (Omit = "kruskal.tree-path.start" or else Paths.Get (Weak_Tree_Path'Result, 1) = U)
         and then (Omit = "kruskal.tree-path.end" or else
           Paths.Get (Weak_Tree_Path'Result, Paths.Last (Weak_Tree_Path'Result)) = V)
         and then (Omit = "kruskal.tree-path.steps" or else Path_Follows_Edges (Edges, Weak_Tree_Path'Result));
   --  Check a tree witness while weakening one named path conjunct.
   --  @param Graph Graph whose spanning tree supplies the path edges.
   --  @param Edges Candidate spanning tree, retaining edge orientation and weight.
   --  @param U Required source vertex.
   --  @param V Required destination vertex.
   --  @param Omit Named endpoint or edge-step conjunct omitted by the control.
   --  @return Supplied path certificate.

   function Weak_Tree_Path
     (Graph : Weighted_Graph; Edges : Edge_Lists.Sequence; U, V : Usize; Omit : String)
     return Paths.Sequence is
   begin
      Judge_IO.Entered := True;
      return Candidate_State.Path;
   end Weak_Tree_Path;
begin
   Ada.Text_IO.Put_Line
     ("BOUNDS Usize " & Usize'Image (Usize'First) & " " & Usize'Image (Usize'Last)
      & " I64 " & I64'Image (I64'First) & " " & I64'Image (I64'Last)
      & " Count 0 " & Index'Base'Image (Index'Last));
   if not Ada.Text_IO.End_Of_File then
      declare
         Id : constant String := Ada.Text_IO.Get_Line;
         --  Stable case identifier.
         Mode : constant String := Ada.Text_IO.Get_Line;
         --  Main tree or a named path-witness contract.
         Target : constant String := Ada.Text_IO.Get_Line;
         --  Path conjunct selected for the control weakening.
         Length : constant Index'Base := Index'Base'Value (Ada.Text_IO.Get_Line);
         --  Number of adjacency rows.
         Graph : Weighted_Graph;
         --  Original directed weighted graph.
         Result : Edge_Lists.Sequence;
         --  Tree candidate returned through the original contract.
         Certificate : Paths.Sequence with Ghost;
         --  Witness candidate returned through the original contract.
      begin
         Judge_IO.Entered := False;
         begin
            for U in 1 .. Length loop
               declare
                  Count : constant Index'Base := Index'Base'Value (Ada.Text_IO.Get_Line);
                  --  Number of outgoing pairs in this row.
                  Row : Adjacency_Lists.Sequence;
                  --  Outgoing adjacency pairs in storage order.
               begin
                  for I in 1 .. Count loop
                     declare
                        V : constant Usize := Usize'Value (Ada.Text_IO.Get_Line);
                        --  Zero-based target vertex.
                        W : constant I64 := I64'Value (Ada.Text_IO.Get_Line);
                        --  Signed edge weight.
                     begin
                        Row := Adjacency_Lists.Add (Row, (V, W));
                     end;
                  end loop;
                  Graph.Adj := Adjacencies.Add (Graph.Adj, Row);
               end;
            end loop;
            Candidate_State.Edges := Read_Edges;
            declare
               U : constant Usize := Usize'Value (Ada.Text_IO.Get_Line);
               --  Certificate start vertex.
               V : constant Usize := Usize'Value (Ada.Text_IO.Get_Line);
               --  Certificate end vertex.
               Path_Length : constant Index'Base := Index'Base'Value (Ada.Text_IO.Get_Line);
               --  Number of path vertices.
            begin
               for I in 1 .. Path_Length loop
                  Candidate_State.Path := Paths.Add
                    (Candidate_State.Path, Usize'Value (Ada.Text_IO.Get_Line));
               end loop;
               begin
                  if Mode = "tree" then
                     Result := Kruskal_MST (Graph);
                     declare
                        Count : constant Index'Base := Index'Base'Value (Ada.Text_IO.Get_Line);
                        --  Number of independently enumerated spanning competitors.
                     begin
                        for I in 1 .. Count loop
                           declare
                              Other : constant Edge_Lists.Sequence := Read_Edges;
                              --  One competitor preserving triples and repetitions.
                           begin
                              if not Control then
                                 Lemma_Optimal (Graph, Other);
                              end if;
                           end;
                        end loop;
                     end;
                  elsif Control and Mode = "tree-path" then
                     Certificate := Weak_Tree_Path (Graph, Candidate_State.Edges, U, V, Target);
                  elsif Control then
                     Certificate := Weak_Path (Graph, U, V, Target);
                  elsif Mode = "graph-path" then
                     Certificate := Witness_Graph_Path (Graph, U, V);
                  else
                     Certificate := Witness_Tree_Path (Graph, Candidate_State.Edges, U, V);
                  end if;
                  Ada.Text_IO.Put_Line ("VERDICT " & Id & " true true");
               exception
                  when E : others =>
                     Ada.Text_IO.Put_Line
                       ("VERDICT " & Id & " " & Judge_IO.Failure
                          (E, (if Control and Mode /= "tree" then "judge.adb" else "kruskal.ads")));
               end;
            end;
         exception
            when E : others =>
               Ada.Text_IO.Put_Line ("VERDICT " & Id & " error " & Ada.Exceptions.Exception_Name (E));
         end;
      end;
   end if;
end Judge;
--  Execute unchanged tree, optimality and path contracts on the framed candidates.
