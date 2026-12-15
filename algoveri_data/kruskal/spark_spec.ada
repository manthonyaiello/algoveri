with Interfaces;
with SPARK.Big_Integers; use SPARK.Big_Integers;
with SPARK.Containers.Functional.Vectors;
with SPARK.Containers.Functional.Infinite_Sequences;

package Kruskal with SPARK_Mode is
   --  Minimum spanning trees of simple weighted directed adjacency graphs.

   --  Candidate acceptance requires a complete termination proof.
   --  Functions must terminate; every termination check must be proved.

   --  <preamble>
   subtype Usize is Interfaces.Unsigned_64;
   --  The full Verus usize range for zero-based vertices.
   subtype I64 is Interfaces.Integer_64;
   --  The full Verus i64 range for edge weights.
   use type Usize, I64;
   type Index is range 1 .. 2 ** 64 - 1;
   --  One-based storage indices covering every possible usize vector length.
   package Integers is new Signed_Conversions (I64);
   --  Mathematical interpretation of signed edge weights.
   type Adjacent_Edge is record
      Target : Usize;
      --  Zero-based destination vertex.
      Weight : I64;
      --  Signed edge weight.
   end record;
   --  One entry of an outgoing adjacency list.
   package Adjacency_Lists is new SPARK.Containers.Functional.Vectors
     (Index_Type => Index, Element_Type => Adjacent_Edge,
      Use_Logical_Equality => True);
   --  Outgoing edges stored at one-based indices.
   package Adjacencies is new SPARK.Containers.Functional.Vectors
     (Index_Type => Index, Element_Type => Adjacency_Lists.Sequence,
      "=" => Adjacency_Lists."=", Use_Logical_Equality => True);
   --  One adjacency list for each zero-based graph vertex.
   type Weighted_Graph is record
      Adj : Adjacencies.Sequence;
      --  Outgoing adjacency lists.
   end record;
   --  A graph whose vertex count is the adjacency vector length.
   type Edge is record
      U : Usize;
      --  Zero-based source vertex in the input graph.
      V : Usize;
      --  Zero-based destination vertex in the input graph.
      W : I64;
      --  Weight of the directed input edge.
   end record;
   --  An edge whose connectivity in a spanning tree is undirected.
   package Edge_Lists is new SPARK.Containers.Functional.Vectors
     (Index_Type => Index, Element_Type => Edge, Use_Logical_Equality => True);
   --  Machine-indexed sequences of edge triples, including repeated triples.
   package Paths is new SPARK.Containers.Functional.Infinite_Sequences
     (Element_Type => Usize, Use_Logical_Equality => True);
   --  Unbounded mathematical sequences of zero-based vertices.

   function Size (Graph : Weighted_Graph) return Usize is
     (Usize (Adjacencies.Last (Graph.Adj)));
   --  Return the number of vertices.
   --  @param Graph Vertex identifiers start at zero; adjacency storage starts
   --  at one.
   --  @return Adjacency storage length; isolated vertices have their own rows.
   function Out_Degree (Graph : Weighted_Graph; U : Usize) return Usize is
     (Usize (Adjacency_Lists.Last
        (Adjacencies.Get (Graph.Adj, Index'Base (U) + 1))))
     with Pre => U < Size (Graph);
   --  Return the number of outgoing edges of U.
   --  @param Graph Vertex identifiers start at zero; adjacency storage starts
   --  at one.
   --  @param U Zero-based source vertex of the edge.
   --  @return Number of entries in the adjacency row at storage position U +
   --  1.
   function Edge_At (Graph : Weighted_Graph; U : Usize; I : Index)
     return Adjacent_Edge is
     (Adjacency_Lists.Get
        (Adjacencies.Get (Graph.Adj, Index'Base (U) + 1), I))
     with Pre => U < Size (Graph) and then Usize (I) <= Out_Degree (Graph, U);
   --  Return the I-th outgoing edge of U.
   --  @param Graph Vertex identifiers start at zero; adjacency storage starts
   --  at one.
   --  @param U Zero-based source vertex of the edge.
   --  @param I One-based edge position within vertex U's adjacency row.
   --  @return Weighted outgoing edge at one-based position I in row U + 1.
   function Well_Formed (Graph : Weighted_Graph) return Boolean is
     (for all U in 1 .. Adjacencies.Last (Graph.Adj) =>
        (for all I in 1 .. Index'Base (Out_Degree (Graph, Usize (U - 1))) =>
           Edge_At (Graph, Usize (U - 1), I).Target < Size (Graph)
           and then
             (for all J in 1 .. Index'Base (Out_Degree (Graph, Usize (U -
               1))) =>
                (if I /= J then
                   Edge_At (Graph, Usize (U - 1), I).Target
                     /= Edge_At (Graph, Usize (U - 1), J).Target))));
   --  Return whether every target is in range and outgoing targets are unique.
   --  @param Graph Vertex identifiers start at zero; adjacency storage starts
   --  at one.
   --  @return True when targets are in range and each adjacency row has
   --  distinct targets.
   function Has_Edge
     (Graph : Weighted_Graph; U, V : Usize; W : I64) return Boolean is
     (U < Size (Graph)
      and then
        (for some I in 1 .. Index'Base (Out_Degree (Graph, U)) =>
           Edge_At (Graph, U, I).Target = V
           and then Edge_At (Graph, U, I).Weight = W));
   --  Return whether the graph contains the directed weighted edge (U,V,W).
   --  @param Graph Vertex identifiers start at zero; adjacency storage starts
   --  at one.
   --  @param U Zero-based source vertex of the edge.
   --  @param V Zero-based destination vertex.
   --  @param W Required signed edge weight.
   --  @return True when the directed edge from U to V has weight W.
   function Graph_Has_Any_Edge
     (Graph : Weighted_Graph; U, V : Usize) return Boolean is
     (U < Size (Graph)
      and then
        (for some I in 1 .. Index'Base (Out_Degree (Graph, U)) =>
           Edge_At (Graph, U, I).Target = V));
   --  Return whether an outgoing edge from U reaches V.
   --  @param Graph Vertex identifiers start at zero; adjacency storage starts
   --  at one.
   --  @param U Zero-based source vertex of the edge.
   --  @param V Zero-based destination vertex.
   --  @return True when the input contains an edge from U to V with some
   --  weight.
   function Are_Valid_Edges
     (Graph : Weighted_Graph; Edges : Edge_Lists.Sequence) return Boolean is
     (for all K in 1 .. Edge_Lists.Last (Edges) =>
        Has_Edge (Graph, Edge_Lists.Get (Edges, K).U,
                  Edge_Lists.Get (Edges, K).V, Edge_Lists.Get (Edges, K).W));
   --  Return whether every directed weighted triple occurs in the input graph.
   --  @param Graph Vertex identifiers start at zero; adjacency storage starts
   --  at one.
   --  @param Edges Selected weighted triples stored with their input edge
   --  orientation.
   --  @return True when each selected weighted triple occurs in the input
   --  graph.
   function Edge_In_Set
     (Edges : Edge_Lists.Sequence; U, V : Usize) return Boolean is
     (for some K in 1 .. Edge_Lists.Last (Edges) =>
        (Edge_Lists.Get (Edges, K).U = U and then Edge_Lists.Get (Edges, K).V
          = V)
        or else
        (Edge_Lists.Get (Edges, K).U = V and then Edge_Lists.Get (Edges, K).V
          = U));
   --  Return whether a triple connects U and V in either orientation.
   --  @param Edges Selected weighted triples stored with their input edge
   --  orientation.
   --  @param U Zero-based source vertex of the edge.
   --  @param V Zero-based destination vertex.
   --  @return True when a selected edge joins U and V in either orientation.
   function Path_Follows_Edges
     (Edges : Edge_Lists.Sequence; P : Paths.Sequence) return Boolean is
     (for all I in P =>
        (if I < Paths.Last (P) then
           Edge_In_Set (Edges, Paths.Get (P, I), Paths.Get (P, I + 1))))
     with Ghost;
   --  Return whether successive vertices of P follow undirected selected
   --  edges.
   --  @param Edges Selected weighted triples stored with their input edge
   --  orientation.
   --  @param P Vertex sequence in path order.
   --  @return True when adjacent path vertices share a selected edge; empty
   --  paths satisfy it.
   function Path_Follows_Graph
     (Graph : Weighted_Graph; P : Paths.Sequence) return Boolean is
     (for all I in P =>
        (if I < Paths.Last (P) then
           Graph_Has_Any_Edge (Graph, Paths.Get (P, I), Paths.Get (P, I + 1))))
     with Ghost;
   --  Return whether successive vertices of P follow directed input edges.
   --  @param Graph Vertex identifiers start at zero; adjacency storage starts
   --  at one.
   --  @param P Vertex sequence in path order.
   --  @return True when adjacent path vertices follow directed input edges;
   --  empty paths satisfy it.
   function Graph_Reachable
     (Graph : Weighted_Graph; U, V, K : Usize) return Boolean is
     (if U >= Size (Graph) or else V >= Size (Graph) then False
      elsif K = 0 then U = V or else Graph_Has_Any_Edge (Graph, U, V)
      else Graph_Reachable (Graph, U, V, K - 1)
        or else
          (Graph_Reachable (Graph, U, K - 1, K - 1)
           and then Graph_Reachable (Graph, K - 1, V, K - 1)))
     with Pre => K <= Size (Graph),
       Subprogram_Variant => (Decreases => K);
   --  Return whether a directed path from U to V has internal vertices below
   --  K.
   --  @param Graph Vertex identifiers start at zero; adjacency storage starts
   --  at one.
   --  @param U Zero-based source vertex of the edge.
   --  @param V Zero-based destination vertex.
   --  @param K Exclusive upper bound on intermediate vertex identifiers.
   --  @return True for a directed path from U to V with intermediate vertices
   --  below K.
   function Graph_Is_Connected (Graph : Weighted_Graph) return Boolean is
     (for all U in 1 .. Adjacencies.Last (Graph.Adj) =>
        (for all V in 1 .. Adjacencies.Last (Graph.Adj) =>
           Graph_Reachable (Graph, Usize (U - 1), Usize (V - 1), Size
             (Graph))));
   --  Return whether every ordered vertex pair has a directed path.
   --  @param Graph Vertex identifiers start at zero; adjacency storage starts
   --  at one.
   --  @return True when every ordered pair of graph vertices is reachable.
   function Edges_Reachable
     (Edges : Edge_Lists.Sequence; N, U, V, K : Usize) return Boolean is
     (if U >= N or else V >= N then False
      elsif K = 0 then U = V or else Edge_In_Set (Edges, U, V)
      else Edges_Reachable (Edges, N, U, V, K - 1)
        or else
          (Edges_Reachable (Edges, N, U, K - 1, K - 1)
           and then Edges_Reachable (Edges, N, K - 1, V, K - 1)))
     with Pre => K <= N,
       Subprogram_Variant => (Decreases => K);
   --  Return whether an undirected path has internal vertices below K, in
   --  0..N-1.
   --  @param Edges Selected weighted triples stored with their input edge
   --  orientation.
   --  @param N Exclusive upper bound on the zero-based vertex identifiers.
   --  @param U Zero-based source vertex of the edge.
   --  @param V Zero-based destination vertex.
   --  @param K Exclusive upper bound on intermediate vertex identifiers.
   --  @return True for an undirected selected-edge path within 0 through N - 1
   --  and intermediates below K.
   function Is_Spanning
     (Graph : Weighted_Graph; Edges : Edge_Lists.Sequence) return Boolean is
     (for all U in 1 .. Adjacencies.Last (Graph.Adj) =>
        (for all V in 1 .. Adjacencies.Last (Graph.Adj) =>
           Edges_Reachable
             (Edges, Size (Graph), Usize (U - 1), Usize (V - 1), Size
               (Graph))));
   --  Return whether selected edges connect every graph vertex pair.
   --  @param Graph Vertex identifiers start at zero; adjacency storage starts
   --  at one.
   --  @param Edges Selected weighted triples stored with their input edge
   --  orientation.
   --  @return True when selected edges connect every pair of input vertices.
   function Is_Spanning_Tree
     (Graph : Weighted_Graph; Edges : Edge_Lists.Sequence) return Boolean is
     (Size (Graph) > 0
      and then Usize (Edge_Lists.Last (Edges)) = Size (Graph) - 1
      and then Are_Valid_Edges (Graph, Edges)
      and then Is_Spanning (Graph, Edges));
   --  Return whether valid selected edges span the graph with exactly N-1
   --  edges.
   --  @param Graph Vertex identifiers start at zero; adjacency storage starts
   --  at one.
   --  @param Edges Selected weighted triples stored with their input edge
   --  orientation.
   --  @return True for a nonempty graph spanned by exactly Size - 1 valid
   --  selected edges.
   function Weight_Prefix
     (Edges : Edge_Lists.Sequence; Last : Index'Base) return Big_Integer is
     (if Last = 0 then 0
      else Weight_Prefix (Edges, Last - 1)
        + Integers.To_Big_Integer (Edge_Lists.Get (Edges, Last).W))
     with Ghost, Pre => Last in 0 .. Edge_Lists.Last (Edges),
       Subprogram_Variant => (Decreases => Last);
   --  Return the mathematical sum of the first Last selected edge weights.
   --  @param Edges Selected weighted triples stored with their input edge
   --  orientation.
   --  @param Last Number of leading elements to include.
   --  @return Mathematical sum of the first Last selected edge weights.
   function Total_Weight (Edges : Edge_Lists.Sequence) return Big_Integer is
     (Weight_Prefix (Edges, Edge_Lists.Last (Edges))) with Ghost;
   --  Return the mathematical sum of the selected edge weights.
   --  @param Edges Selected weighted triples stored with their input edge
   --  orientation.
   --  @return Mathematical sum of all selected edge weights, including
   --  negative weights.
   function Weights_Bounded (Graph : Weighted_Graph) return Boolean is
     (Size (Graph) <= 100_000
      and then
        (for all U in 1 .. Adjacencies.Last (Graph.Adj) =>
           (for all I in 1 .. Index'Base (Out_Degree (Graph, Usize (U - 1))) =>
              Edge_At (Graph, Usize (U - 1), I).Weight in -100_000 ..
                100_000)));
   --  Return whether the original vertex-count and edge-weight bounds hold.
   --  @param Graph Vertex identifiers start at zero; adjacency storage starts
   --  at one.
   --  @return True when the vertex count and signed edge weights satisfy the
   --  supplied bounds.
   --  </preamble>

   --  <helpers>
   --  </helpers>
   --  <proofs>
   --  </proofs>

   --  <spec>
   function Kruskal_MST (Graph : Weighted_Graph) return Edge_Lists.Sequence
     with Pre => Well_Formed (Graph) and then Size (Graph) > 0
         and then Weights_Bounded (Graph) and then Graph_Is_Connected (Graph),
       Post => Is_Spanning_Tree (Graph, Kruskal_MST'Result);
   --  Return a minimum spanning tree, with optimality stated by Lemma_Optimal.
   --  @param Graph Vertex identifiers start at zero; adjacency storage starts
   --  at one.
   --  @return Exactly Size - 1 valid selected edges forming a minimum-weight
   --  spanning tree.

   function Witness_Graph_Path
     (Graph : Weighted_Graph; U, V : Usize) return Paths.Sequence
     with Ghost,
       Pre => Well_Formed (Graph) and then Size (Graph) > 0
         and then Weights_Bounded (Graph) and then Graph_Is_Connected (Graph)
         and then U < Size (Graph) and then V < Size (Graph),
       Post => Paths.Length (Witness_Graph_Path'Result) > 0
         and then Paths.Get (Witness_Graph_Path'Result, 1) = U
         and then Paths.Get
           (Witness_Graph_Path'Result, Paths.Last
             (Witness_Graph_Path'Result)) = V
         and then Path_Follows_Graph (Graph, Witness_Graph_Path'Result);
   --  Return a directed input path witnessing the connectivity precondition.
   --  @param Graph Vertex identifiers start at zero; adjacency storage starts
   --  at one.
   --  @param U Zero-based source vertex of the edge.
   --  @param V Zero-based destination vertex.
   --  @return A nonempty directed input path beginning at U and ending at V.

   function Witness_Tree_Path
     (Graph : Weighted_Graph; Edges : Edge_Lists.Sequence; U, V : Usize)
     return Paths.Sequence
     with Ghost,
       Pre => Well_Formed (Graph) and then Weights_Bounded (Graph)
         and then Is_Spanning_Tree (Graph, Edges)
         and then U < Size (Graph) and then V < Size (Graph),
       Post => Paths.Length (Witness_Tree_Path'Result) > 0
         and then Paths.Get (Witness_Tree_Path'Result, 1) = U
         and then Paths.Get
           (Witness_Tree_Path'Result, Paths.Last (Witness_Tree_Path'Result))
             = V
         and then Path_Follows_Edges (Edges, Witness_Tree_Path'Result);
   --  Return an undirected selected-edge path witnessing tree connectivity.
   --  @param Graph Vertex identifiers start at zero; adjacency storage starts
   --  at one.
   --  @param Edges Selected weighted triples stored with their input edge
   --  orientation.
   --  @param U Zero-based source vertex of the edge.
   --  @param V Zero-based destination vertex.
   --  @return A nonempty undirected selected-edge path beginning at U and
   --  ending at V.

   procedure Lemma_Optimal
     (Graph : Weighted_Graph; Other : Edge_Lists.Sequence)
     with Ghost, Always_Terminates,
       Pre => Well_Formed (Graph) and then Size (Graph) > 0
         and then Weights_Bounded (Graph) and then Graph_Is_Connected (Graph)
         and then Is_Spanning_Tree (Graph, Other),
       Post => Total_Weight (Kruskal_MST (Graph)) <= Total_Weight (Other);
   --  Prove that the returned tree weighs no more than any other spanning
   --  tree.
   --  @param Graph Vertex identifiers start at zero; adjacency storage starts
   --  at one.
   --  @param Other Arbitrary spanning tree whose weight is compared with the
   --  result.
   --  </spec>
end Kruskal;

package body Kruskal with SPARK_Mode is
   --  <code>
   function Kruskal_MST (Graph : Weighted_Graph) return Edge_Lists.Sequence is
   begin
      raise Program_Error;
      return Edge_Lists.Empty_Sequence;
   end Kruskal_MST;

   function Witness_Graph_Path
     (Graph : Weighted_Graph; U, V : Usize) return Paths.Sequence is
   begin
      raise Program_Error;
      return Paths.Empty_Sequence;
   end Witness_Graph_Path;

   function Witness_Tree_Path
     (Graph : Weighted_Graph; Edges : Edge_Lists.Sequence; U, V : Usize)
     return Paths.Sequence is
   begin
      raise Program_Error;
      return Paths.Empty_Sequence;
   end Witness_Tree_Path;

   procedure Lemma_Optimal
     (Graph : Weighted_Graph; Other : Edge_Lists.Sequence) is
   begin
      raise Program_Error;
   end Lemma_Optimal;
   --  </code>
end Kruskal;
