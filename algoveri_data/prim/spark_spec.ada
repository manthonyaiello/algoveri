with Interfaces;
with SPARK.Big_Integers; use SPARK.Big_Integers;
with SPARK.Containers.Formal.Unbounded_Vectors;
with SPARK.Containers.Functional.Infinite_Sequences;

package Prim with SPARK_Mode is
   --  Minimum spanning trees of weighted adjacency graphs.

   --  <preamble>
   subtype Usize is Interfaces.Unsigned_64;
   --  The machine vertex-index type.
   subtype I64 is Interfaces.Integer_64;
   --  The machine edge-weight type.
   use type Usize, I64;
   package Integers is new Signed_Conversions (I64);
   --  Mathematical interpretation of edge weights.
   type Neighbor is record
      Target : Usize;
      --  Zero-based destination vertex.
      Weight : I64;
      --  Weight of the directed adjacency entry.
   end record;
   --  A weighted outgoing adjacency entry.
   package Neighbors is new SPARK.Containers.Formal.Unbounded_Vectors
     (Index_Type => Positive, Element_Type => Neighbor);
   --  An adjacency row in storage order.
   package Adjacencies is new SPARK.Containers.Formal.Unbounded_Vectors
     (Index_Type => Positive, Element_Type => Neighbors.Vector,
      "=" => Neighbors."=");
   --  One adjacency row for each vertex.
   type Weighted_Graph is record
      Adj : Adjacencies.Vector;
      --  One-based storage for zero-based vertices.
   end record;
   --  A graph represented by adjacency vectors.
   type Edge is record
      U, V : Usize;
      --  Stored source and destination vertices.
      Weight : I64;
      --  Weight of the stored directed edge.
   end record;
   --  An edge retaining its original orientation and weight.
   package Trees is new SPARK.Containers.Formal.Unbounded_Vectors
     (Index_Type => Positive, Element_Type => Edge);
   --  Sequences of candidate spanning-tree edges.
   package Paths is new SPARK.Containers.Functional.Infinite_Sequences
     (Element_Type => Usize, Use_Logical_Equality => True);
   --  Mathematical vertex sequences indexed from one.

   function Size (Graph : Weighted_Graph) return Natural is
     (Adjacencies.Last_Index (Graph.Adj));
   --  Return the number of vertices.
   --  @param Graph Vertex identifiers start at zero; adjacency storage starts
   --  at one.
   --  @return Adjacency storage length; isolated vertices have their own rows.
   function Out_Degree (Graph : Weighted_Graph; U : Positive) return Natural is
     (Neighbors.Last_Index (Adjacencies.Element (Graph.Adj, U)))
     with Pre => U <= Size (Graph);
   --  Return the number of entries in storage row U.
   --  @param Graph Vertex identifiers start at zero; adjacency storage starts
   --  at one.
   --  @param U One-based adjacency storage row.
   --  @return Number of edges stored in one-based adjacency row U.
   function Edge_At (Graph : Weighted_Graph; U, I : Positive) return Neighbor
     is
     (Neighbors.Element (Adjacencies.Element (Graph.Adj, U), I))
     with Pre => U <= Size (Graph) and then I <= Out_Degree (Graph, U);
   --  Return entry I from storage row U.
   --  @param Graph Vertex identifiers start at zero; adjacency storage starts
   --  at one.
   --  @param U One-based adjacency storage row.
   --  @param I One-based edge position within storage row U.
   --  @return Weighted edge at one-based position I in storage row U.
   function Well_Formed (Graph : Weighted_Graph) return Boolean is
     ((for all U in 1 .. Size (Graph) =>
         (for all I in 1 .. Out_Degree (Graph, U) =>
            Edge_At (Graph, U, I).Target < Usize (Size (Graph))))
      and then
        (for all U in 1 .. Size (Graph) =>
           (for all I in 1 .. Out_Degree (Graph, U) =>
              (for all J in 1 .. Out_Degree (Graph, U) =>
                 (if I /= J then
                    Edge_At (Graph, U, I).Target /= Edge_At (Graph, U,
                      J).Target)))));
   --  Return whether targets are vertices and each row has distinct targets.
   --  @param Graph Vertex identifiers start at zero; adjacency storage starts
   --  at one.
   --  @return True when targets are in range and each row has distinct
   --  targets.
   function Weights_Bounded (Graph : Weighted_Graph) return Boolean is
     (Size (Graph) <= 100_000
      and then
        (for all U in 1 .. Size (Graph) =>
           (for all I in 1 .. Out_Degree (Graph, U) =>
              Edge_At (Graph, U, I).Weight in -100_000 .. 100_000)));
   --  Return whether the original vertex-count and edge-weight bounds hold.
   --  @param Graph Vertex identifiers start at zero; adjacency storage starts
   --  at one.
   --  @return True when the supplied vertex-count and signed edge-weight
   --  bounds hold.
   function Has_Edge
     (Graph : Weighted_Graph; U, V : Usize; W : I64) return Boolean is
     (U < Usize (Size (Graph))
      and then
        (for some I in 1 .. Out_Degree (Graph, Natural (U) + 1) =>
           Edge_At (Graph, Natural (U) + 1, I).Target = V
           and then Edge_At (Graph, Natural (U) + 1, I).Weight = W))
     with Ghost;
   --  Return whether the exact directed edge occurs in the graph.
   --  @param Graph Vertex identifiers start at zero; adjacency storage starts
   --  at one.
   --  @param U Zero-based source vertex of the edge.
   --  @param V Zero-based destination vertex.
   --  @param W Required signed edge weight.
   --  @return True when the directed edge from U to V has exactly weight W.
   function Graph_Has_Any_Edge
     (Graph : Weighted_Graph; U, V : Usize) return Boolean is
     (U < Usize (Size (Graph))
      and then
        (for some I in 1 .. Out_Degree (Graph, Natural (U) + 1) =>
           Edge_At (Graph, Natural (U) + 1, I).Target = V))
     with Ghost;
   --  Return whether a directed edge connects U to V.
   --  @param Graph Vertex identifiers start at zero; adjacency storage starts
   --  at one.
   --  @param U Zero-based source vertex of the edge.
   --  @param V Zero-based destination vertex.
   --  @return True when the input contains a directed edge from U to V with
   --  some weight.
   function Are_Valid_Edges
     (Graph : Weighted_Graph; Tree : Trees.Vector) return Boolean is
     (for all I in 1 .. Trees.Last_Index (Tree) =>
        Has_Edge (Graph, Trees.Element (Tree, I).U,
                  Trees.Element (Tree, I).V, Trees.Element (Tree, I).Weight))
     with Ghost;
   --  Return whether every candidate edge is present in the graph.
   --  @param Graph Vertex identifiers start at zero; adjacency storage starts
   --  at one.
   --  @param Tree Selected weighted triples; connectivity treats their
   --  endpoints as undirected.
   --  @return True when each candidate weighted triple occurs in the input
   --  graph.
   function Edge_In_Set (Tree : Trees.Vector; U, V : Usize) return Boolean is
     (for some I in 1 .. Trees.Last_Index (Tree) =>
        (Trees.Element (Tree, I).U = U and then Trees.Element (Tree, I).V = V)
        or else
        (Trees.Element (Tree, I).U = V and then Trees.Element (Tree, I).V = U))
     with Ghost;
   --  Return whether an edge joins U and V in either orientation.
   --  @param Tree Selected weighted triples; connectivity treats their
   --  endpoints as undirected.
   --  @param U Zero-based source vertex of the edge.
   --  @param V Zero-based destination vertex.
   --  @return True when a candidate edge joins U and V in either orientation.
   function Path_Follows_Graph
     (Graph : Weighted_Graph; P : Paths.Sequence) return Boolean is
     (for all I in P =>
        (if I < Paths.Last (P) then
           Graph_Has_Any_Edge (Graph, Paths.Get (P, I), Paths.Get (P, I + 1))))
     with Ghost;
   --  Return whether consecutive vertices follow directed graph edges.
   --  @param Graph Vertex identifiers start at zero; adjacency storage starts
   --  at one.
   --  @param P Vertex sequence in path order.
   --  @return True when successive vertices follow directed input edges; empty
   --  paths satisfy it.
   function Path_Follows_Edges
     (Tree : Trees.Vector; P : Paths.Sequence) return Boolean is
     (for all I in P =>
        (if I < Paths.Last (P) then
           Edge_In_Set (Tree, Paths.Get (P, I), Paths.Get (P, I + 1))))
     with Ghost;
   --  Return whether consecutive vertices follow undirected tree edges.
   --  @param Tree Selected weighted triples; connectivity treats their
   --  endpoints as undirected.
   --  @param P Vertex sequence in path order.
   --  @return True when successive vertices share selected edges; empty paths
   --  satisfy it.

   function Graph_Reachable
     (Graph : Weighted_Graph; U, V : Usize; Through : Natural) return Boolean
       is
     (U = V
      or else Graph_Has_Any_Edge (Graph, U, V)
      or else
        (Through > 0
         and then
           (Graph_Reachable (Graph, U, V, Through - 1)
            or else
              (Graph_Reachable (Graph, U, Usize (Through - 1), Through - 1)
               and then Graph_Reachable
                 (Graph, Usize (Through - 1), V, Through - 1)))))
     with Ghost, Subprogram_Variant => (Decreases => Through);
   --  Return whether a directed path uses intermediate vertices below Through.
   --  @param Graph Vertex identifiers start at zero; adjacency storage starts
   --  at one.
   --  @param U Zero-based source vertex of the edge.
   --  @param V Zero-based destination vertex.
   --  @param Through Exclusive upper bound on intermediate vertex identifiers.
   --  @return True for a directed path from U to V with intermediates below
   --  Through.
   function Graph_Is_Connected (Graph : Weighted_Graph) return Boolean is
     (Size (Graph) > 0
      and then
        (for all U in 0 .. Size (Graph) - 1 =>
           (for all V in 0 .. Size (Graph) - 1 =>
              Graph_Reachable
                (Graph, Usize (U), Usize (V), Size (Graph)))))
     with Ghost;
   --  Return whether every vertex pair has a directed path.
   --  @param Graph Vertex identifiers start at zero; adjacency storage starts
   --  at one.
   --  @return True when every ordered vertex pair is reachable in the input
   --  graph.
   function Tree_Reachable
     (Tree : Trees.Vector; U, V : Usize; Through : Natural) return Boolean is
     (U = V
      or else Edge_In_Set (Tree, U, V)
      or else
        (Through > 0
         and then
           (Tree_Reachable (Tree, U, V, Through - 1)
            or else
              (Tree_Reachable (Tree, U, Usize (Through - 1), Through - 1)
               and then Tree_Reachable
                 (Tree, Usize (Through - 1), V, Through - 1)))))
     with Ghost, Subprogram_Variant => (Decreases => Through);
   --  Return whether an undirected path uses intermediate vertices below
   --  Through.
   --  @param Tree Selected weighted triples; connectivity treats their
   --  endpoints as undirected.
   --  @param U Zero-based source vertex of the edge.
   --  @param V Zero-based destination vertex.
   --  @param Through Exclusive upper bound on intermediate vertex identifiers.
   --  @return True for an undirected selected-edge path with intermediates
   --  below Through.
   function Is_Spanning_Tree
     (Graph : Weighted_Graph; Tree : Trees.Vector) return Boolean is
     (Size (Graph) > 0
      and then Trees.Last_Index (Tree) = Size (Graph) - 1
      and then Are_Valid_Edges (Graph, Tree)
      and then
        (for all U in 0 .. Size (Graph) - 1 =>
           (for all V in 0 .. Size (Graph) - 1 =>
              Tree_Reachable
                (Tree, Usize (U), Usize (V), Size (Graph)))))
     with Ghost;
   --  Return whether the candidate has valid edges, spans, and has N-1 edges.
   --  @param Graph Vertex identifiers start at zero; adjacency storage starts
   --  at one.
   --  @param Tree Selected weighted triples; connectivity treats their
   --  endpoints as undirected.
   --  @return True for exactly Size - 1 valid edges connecting every input
   --  vertex.
   function Weight_Prefix
     (Tree : Trees.Vector; Count : Natural) return Big_Integer is
     (if Count = 0 then 0
      else Weight_Prefix (Tree, Count - 1)
        + Integers.To_Big_Integer (Trees.Element (Tree, Count).Weight))
     with Ghost, Pre => Count <= Trees.Last_Index (Tree),
       Subprogram_Variant => (Decreases => Count);
   --  Return the mathematical sum of the first Count edge weights.
   --  @param Tree Selected weighted triples; connectivity treats their
   --  endpoints as undirected.
   --  @param Count Number of leading selected edges included in the weight.
   --  @return Mathematical sum of the first Count selected edge weights.
   function Total_Weight (Tree : Trees.Vector) return Big_Integer is
     (Weight_Prefix (Tree, Trees.Last_Index (Tree))) with Ghost;
   --  Return the mathematical sum of all candidate edge weights.
   --  @param Tree Selected weighted triples; connectivity treats their
   --  endpoints as undirected.
   --  @return Mathematical sum of all selected edge weights, including
   --  negative weights.
   --  </preamble>

   --  <helpers>
   --  </helpers>
   --  <proofs>
   --  </proofs>

   --  <spec>
   function Prim_MST (Graph : Weighted_Graph) return Trees.Vector
     with Pre => Well_Formed (Graph)
         and then Size (Graph) > 0
         and then Weights_Bounded (Graph)
         and then Graph_Is_Connected (Graph),
       Post => Is_Spanning_Tree (Graph, Prim_MST'Result);
   --  Return a minimum spanning tree, with optimality stated by Lemma_Minimum.
   --  @param Graph Vertex identifiers start at zero; adjacency storage starts
   --  at one.
   --  @return Exactly Size - 1 edges forming a minimum-weight spanning tree.

   function Witness_Graph_Path
     (Graph : Weighted_Graph; U, V : Usize) return Paths.Sequence
     with Ghost,
       Pre => Well_Formed (Graph) and then Size (Graph) > 0
         and then Weights_Bounded (Graph) and then Graph_Is_Connected (Graph)
         and then U < Usize (Size (Graph)) and then V < Usize (Size (Graph)),
       Post => Paths.Length (Witness_Graph_Path'Result) > 0
         and then Paths.Get (Witness_Graph_Path'Result, 1) = U
         and then Paths.Get
           (Witness_Graph_Path'Result, Paths.Last
             (Witness_Graph_Path'Result)) = V
         and then Path_Follows_Graph (Graph, Witness_Graph_Path'Result);
   --  Return a directed path witnessing the input connectivity precondition.
   --  @param Graph Vertex identifiers start at zero; adjacency storage starts
   --  at one.
   --  @param U Zero-based source vertex of the edge.
   --  @param V Zero-based destination vertex.
   --  @return A nonempty directed input path beginning at U and ending at V.

   function Witness_Tree_Path
     (Graph : Weighted_Graph; Tree : Trees.Vector; U, V : Usize)
      return Paths.Sequence
     with Ghost,
       Pre => Well_Formed (Graph) and then Size (Graph) > 0
         and then Weights_Bounded (Graph) and then Graph_Is_Connected (Graph)
         and then Is_Spanning_Tree (Graph, Tree)
         and then U < Usize (Size (Graph)) and then V < Usize (Size (Graph)),
       Post => Paths.Length (Witness_Tree_Path'Result) > 0
         and then Paths.Get (Witness_Tree_Path'Result, 1) = U
         and then Paths.Get
           (Witness_Tree_Path'Result, Paths.Last (Witness_Tree_Path'Result))
             = V
         and then Path_Follows_Edges
           (Tree, Witness_Tree_Path'Result);
   --  Return an undirected path witnessing connectivity of any spanning tree.
   --  @param Graph Vertex identifiers start at zero; adjacency storage starts
   --  at one.
   --  @param Tree Selected weighted triples; connectivity treats their
   --  endpoints as undirected.
   --  @param U Zero-based source vertex of the edge.
   --  @param V Zero-based destination vertex.
   --  @return A nonempty undirected selected-edge path beginning at U and
   --  ending at V.

   procedure Lemma_Minimum (Graph : Weighted_Graph; Other : Trees.Vector)
     with Ghost, Always_Terminates,
       Pre => Well_Formed (Graph) and then Size (Graph) > 0
         and then Weights_Bounded (Graph) and then Graph_Is_Connected (Graph)
         and then Is_Spanning_Tree (Graph, Other),
       Post => Total_Weight (Prim_MST (Graph)) <= Total_Weight (Other);
   --  Prove minimal total weight against any spanning tree of the input graph.
   --  @param Graph Vertex identifiers start at zero; adjacency storage starts
   --  at one.
   --  @param Other Arbitrary spanning tree whose weight is compared with the
   --  result.
   --  </spec>
end Prim;

package body Prim with SPARK_Mode is
   --  <code>
   function Prim_MST (Graph : Weighted_Graph) return Trees.Vector is
   begin
      raise Program_Error;
      return Trees.Empty_Vector;
   end Prim_MST;

   function Witness_Graph_Path
     (Graph : Weighted_Graph; U, V : Usize) return Paths.Sequence is
   begin
      raise Program_Error;
      return Paths.Empty_Sequence;
   end Witness_Graph_Path;

   function Witness_Tree_Path
     (Graph : Weighted_Graph; Tree : Trees.Vector; U, V : Usize)
      return Paths.Sequence is
   begin
      raise Program_Error;
      return Paths.Empty_Sequence;
   end Witness_Tree_Path;

   procedure Lemma_Minimum (Graph : Weighted_Graph; Other : Trees.Vector) is
   begin
      raise Program_Error;
   end Lemma_Minimum;
   --  </code>
end Prim;
