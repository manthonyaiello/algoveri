with Interfaces;
with SPARK.Big_Integers; use SPARK.Big_Integers;
with SPARK.Containers.Formal.Unbounded_Vectors;
with SPARK.Containers.Functional.Infinite_Sequences;

package Dijkstra with SPARK_Mode is
   --  Shortest distances in a simple directed graph with nonnegative weights.

   --  <preamble>
   subtype Usize is Interfaces.Unsigned_64;
   --  The full 64-bit machine vertex-index range.
   subtype I64 is Interfaces.Integer_64;
   --  Signed 64-bit edge weights and returned distances.
   use type Usize, I64;
   package Integers is new Signed_Conversions (I64);
   --  Mathematical interpretation of signed machine integers.
   type Edge is record
      Target : Usize;
      --  Zero-based destination vertex.
      Weight : I64;
      --  Signed edge weight.
   end record;
   --  An outgoing weighted edge.
   package Edges is new SPARK.Containers.Formal.Unbounded_Vectors
     (Index_Type => Positive, Element_Type => Edge);
   --  Outgoing edges of a vertex, in arbitrary order.
   package Adjacencies is new SPARK.Containers.Formal.Unbounded_Vectors
     (Index_Type => Positive, Element_Type => Edges.Vector, "=" => Edges."=");
   --  One-based adjacency storage for zero-based graph vertices.
   type Weighted_Graph is record
      Adj : Adjacencies.Vector;
      --  Outgoing adjacency vectors.
   end record;
   --  A graph whose vertex count is the adjacency vector length.
   type Optional_Distance (Present : Boolean := False) is record
      case Present is
         when True =>
            Distance : I64;
            --  Distance for a reachable vertex.
         when False => null;
      end case;
   end record;
   --  An optional distance for a graph vertex.
   --  @field Present True when Distance is available.
   package Distances is new SPARK.Containers.Formal.Unbounded_Vectors
     (Index_Type => Positive, Element_Type => Optional_Distance);
   --  One optional distance for each graph vertex.
   package Paths is new SPARK.Containers.Functional.Infinite_Sequences
     (Element_Type => Usize, Use_Logical_Equality => True);
   --  Unbounded sequences of zero-based vertices, indexed from one.
   function Size (Graph : Weighted_Graph) return Natural is
     (Adjacencies.Last_Index (Graph.Adj));
   --  Return the number of vertices.
   --  @param Graph Vertex identifiers start at zero; adjacency storage starts
   --  at one.
   --  @return Length of Graph.Adj; isolated vertices have their own rows.
   function Out_Degree (Graph : Weighted_Graph; U : Positive) return Natural is
     (Edges.Last_Index (Adjacencies.Element (Graph.Adj, U)))
     with Pre => U <= Size (Graph);
   --  Return the number of edges stored for the vertex at storage index U.
   --  @param Graph Vertex identifiers start at zero; adjacency storage starts
   --  at one.
   --  @param U One-based adjacency storage row.
   --  @return Number of edges in storage row U.
   function Edge_At (Graph : Weighted_Graph; U, I : Positive) return Edge is
     (Edges.Element (Adjacencies.Element (Graph.Adj, U), I))
     with Pre => U <= Size (Graph) and then I <= Out_Degree (Graph, U);
   --  Return the I-th edge stored for the vertex at storage index U.
   --  @param Graph Vertex identifiers start at zero; adjacency storage starts
   --  at one.
   --  @param U One-based adjacency storage row.
   --  @param I One-based position within the selected edge row.
   --  @return Edge at one-based position I in storage row U.
   function Well_Formed (Graph : Weighted_Graph) return Boolean is
     ((for all U in 1 .. Size (Graph) =>
         (for all I in 1 .. Out_Degree (Graph, U) =>
            Edge_At (Graph, U, I).Target < Usize (Size (Graph))))
      and then
        (for all U in 1 .. Size (Graph) =>
           (for all I in 1 .. Out_Degree (Graph, U) =>
              (for all J in 1 .. Out_Degree (Graph, U) =>
                 (if I /= J then
                    Edge_At (Graph, U, I).Target
                      /= Edge_At (Graph, U, J).Target)))));
   --  Return whether every target is a vertex and no vertex has two edges
   --  to the same target.
   --  @param Graph Vertex identifiers start at zero; adjacency storage starts
   --  at one.
   --  @return True when targets are in range and each row has distinct
   --  targets.
   function Has_Edge
     (Graph : Weighted_Graph; U, V : Usize; W : I64) return Boolean is
     (U < Usize (Size (Graph))
      and then
        (for some I in 1 .. Out_Degree (Graph, Natural (U) + 1) =>
           Edge_At (Graph, Natural (U) + 1, I).Target = V
           and then Edge_At (Graph, Natural (U) + 1, I).Weight = W))
     with Ghost;
   --  Return whether U has an edge to V of weight W.
   --  @param Graph Vertex identifiers start at zero; adjacency storage starts
   --  at one.
   --  @param U Candidate zero-based source; an out-of-range source gives
   --  False.
   --  @param V Target identifier to match against stored edges.
   --  @param W Signed weight required on the edge.
   --  @return True when an edge from U to V has weight W.
   function Connected (Graph : Weighted_Graph; U, V : Usize) return Boolean is
     (U < Usize (Size (Graph))
      and then
        (for some I in 1 .. Out_Degree (Graph, Natural (U) + 1) =>
           Edge_At (Graph, Natural (U) + 1, I).Target = V))
     with Ghost;
   --  Test whether an edge connects U to V, regardless of its weight.
   --  @param Graph Vertex identifiers start at zero; adjacency storage starts
   --  at one.
   --  @param U Candidate zero-based source; an out-of-range source gives
   --  False.
   --  @param V Target identifier to match against stored edges.
   --  @return True when a weight W exists with Has_Edge (Graph, U, V, W).
   function Is_Path
     (Graph : Weighted_Graph; P : Paths.Sequence) return Boolean is
     (Paths.Length (P) > 0
      and then
        (for all I in P =>
           (if I < Paths.Last (P) then
              Connected (Graph, Paths.Get (P, I), Paths.Get (P, I + 1)))))
     with Ghost;
   --  Return whether P is nonempty and each vertex has an edge to the next.
   --  @param Graph Vertex identifiers start at zero; adjacency storage starts
   --  at one.
   --  @param P Vertex sequence in traversal order.
   --  @return True for a nonempty sequence with an edge between adjacent
   --  vertices.
   function Weight_To
     (Row : Edges.Vector; V : Usize; Last : Natural) return I64 is
     (if Last = 0 then 0
      elsif Edges.Element (Row, Last).Target = V then
        Edges.Element (Row, Last).Weight
      else Weight_To (Row, V, Last - 1))
     with Ghost,
       Pre => Last <= Edges.Last_Index (Row),
       Subprogram_Variant => (Decreases => Last);
   --  Return the weight of an edge to V among the first Last edges of Row.
   --  @param Row Outgoing edges of one vertex.
   --  @param V Target identifier to match against the prefix entries.
   --  @param Last Number of leading edges in Row to inspect.
   --  @return Weight at the highest matching index not exceeding Last, or
   --  zero if the prefix contains no edge to V.
   function Edge_Weight (Graph : Weighted_Graph; U, V : Usize) return I64 is
     (if U < Usize (Size (Graph)) then
         Weight_To (Adjacencies.Element (Graph.Adj, Natural (U) + 1), V,
                    Out_Degree (Graph, Natural (U) + 1))
      else 0)
     with Ghost;
   --  Return the weight of the last stored edge from U to V. A well-formed
   --  graph has at most one such edge. Missing edges and out-of-range U give
   --  zero; contracts use this weight only for existing edges.
   --  @param Graph Vertex identifiers start at zero; adjacency storage starts
   --  at one.
   --  @param U Candidate zero-based source; an out-of-range source gives zero.
   --  @param V Target identifier to match against stored edges.
   --  @return Weight at the highest matching adjacency index, or zero when no
   --  edge matches or U is out of range.
   function Path_Weight
     (Graph : Weighted_Graph; P : Paths.Sequence) return Big_Integer is
     (if Paths.Length (P) < 2 then 0
      else Path_Weight (Graph, Paths.Remove (P, Paths.Last (P)))
        + Integers.To_Big_Integer
            (Edge_Weight (Graph, Paths.Get (P, Paths.Last (P) - 1),
                          Paths.Get (P, Paths.Last (P)))))
     with Ghost, Subprogram_Variant => (Decreases => Paths.Length (P));
   --  Return the mathematical sum of the weights of the edges along P.
   --  @param Graph Vertex identifiers start at zero; adjacency storage starts
   --  at one.
   --  @param P Vertex sequence in traversal order.
   --  @return Sum of edge weights, or zero for fewer than two vertices.
   function Weights_Non_Negative (Graph : Weighted_Graph) return Boolean is
     (for all U in 1 .. Size (Graph) =>
        (for all I in 1 .. Out_Degree (Graph, U) =>
           Edge_At (Graph, U, I).Weight >= 0));
   --  Return whether every edge weight is nonnegative.
   --  @param Graph Vertex identifiers start at zero; adjacency storage starts
   --  at one.
   --  @return True when every stored edge has a nonnegative weight.
   function Weights_And_Size_Bounded (Graph : Weighted_Graph) return Boolean is
     (Size (Graph) <= 100_000
      and then
        (for all U in 1 .. Size (Graph) =>
           (for all I in 1 .. Out_Degree (Graph, U) =>
              Edge_At (Graph, U, I).Weight in -100_000 .. 100_000)));
   --  Return whether the graph has at most 100,000 vertices and every edge
   --  weight has absolute value at most 100,000.
   --  @param Graph Vertex identifiers start at zero; adjacency storage starts
   --  at one.
   --  @return True when the vertex count and weight bounds hold.
   --  </preamble>

   --  <helpers>
   --  </helpers>
   --  <proofs>
   --  </proofs>

   --  <spec>
   function Shortest_Paths
     (Graph : Weighted_Graph; Start : Usize) return Distances.Vector
     with Pre => Well_Formed (Graph)
         and then Start < Usize (Size (Graph))
         and then Weights_Non_Negative (Graph)
         and then Weights_And_Size_Bounded (Graph),
       Post => Distances.Last_Index (Shortest_Paths'Result) = Size (Graph);
   --  Return one optional distance per vertex: the weight of a shortest path
   --  from Start, or None for a vertex no path reaches. Witness_Path and
   --  Lemma_No_Shorter state that property of the result.
   --  @param Graph Vertex identifiers start at zero; adjacency storage starts
   --  at one.
   --  @param Start Zero-based source vertex.
   --  @return One optional distance per vertex in vertex-index order.

   function Witness_Path
     (Graph : Weighted_Graph; Start, V : Usize) return Paths.Sequence
     with Ghost,
       Pre => Well_Formed (Graph)
         and then Start < Usize (Size (Graph))
         and then Weights_Non_Negative (Graph)
         and then Weights_And_Size_Bounded (Graph)
         and then V < Usize (Size (Graph))
         and then Distances.Element
           (Shortest_Paths (Graph, Start), Natural (V) + 1).Present,
       Post => Is_Path (Graph, Witness_Path'Result)
         and then Paths.Get (Witness_Path'Result, 1) = Start
         and then Paths.Get
           (Witness_Path'Result, Paths.Last (Witness_Path'Result)) = V
         and then Path_Weight (Graph, Witness_Path'Result)
           = Integers.To_Big_Integer
               (Distances.Element
                  (Shortest_Paths (Graph, Start), Natural (V) + 1).Distance);
   --  Return a path from Start to V whose weight is the distance reported
   --  for V: every reported distance is attained.
   --  @param Graph Vertex identifiers start at zero; adjacency storage starts
   --  at one.
   --  @param Start Zero-based source vertex.
   --  @param V Zero-based destination vertex.
   --  @return A nonempty path beginning at Start and ending at V.

   procedure Lemma_No_Shorter
     (Graph : Weighted_Graph; Start : Usize; P : Paths.Sequence)
     with Ghost,
       Always_Terminates,
       Pre => Well_Formed (Graph)
         and then Start < Usize (Size (Graph))
         and then Weights_Non_Negative (Graph)
         and then Weights_And_Size_Bounded (Graph)
         and then Is_Path (Graph, P)
         and then Paths.Get (P, 1) = Start,
       Post => Paths.Get (P, Paths.Last (P)) < Usize (Size (Graph))
         and then Distances.Element
           (Shortest_Paths (Graph, Start),
            Natural (Paths.Get (P, Paths.Last (P))) + 1).Present
         and then Path_Weight (Graph, P)
           >= Integers.To_Big_Integer
                (Distances.Element
                   (Shortest_Paths (Graph, Start),
                    Natural (Paths.Get (P, Paths.Last (P))) + 1).Distance);
   --  Prove that any path from Start ends at a vertex with a reported
   --  distance, and weighs at least that distance: no path is shorter, and
   --  a vertex reported as None is reached by no path.
   --  @param Graph Vertex identifiers start at zero; adjacency storage starts
   --  at one.
   --  @param Start Zero-based source vertex.
   --  @param P Vertex sequence in traversal order.
   --  </spec>
end Dijkstra;
package body Dijkstra with SPARK_Mode is
   --  <code>
   function Shortest_Paths
     (Graph : Weighted_Graph; Start : Usize) return Distances.Vector is
   begin
      raise Program_Error;
      return Distances.Empty_Vector;
   end Shortest_Paths;

   function Witness_Path
     (Graph : Weighted_Graph; Start, V : Usize) return Paths.Sequence is
   begin
      raise Program_Error;
      return Paths.Empty_Sequence;
   end Witness_Path;

   procedure Lemma_No_Shorter
     (Graph : Weighted_Graph; Start : Usize; P : Paths.Sequence) is
   begin
      raise Program_Error;
   end Lemma_No_Shorter;
   --  </code>
end Dijkstra;
