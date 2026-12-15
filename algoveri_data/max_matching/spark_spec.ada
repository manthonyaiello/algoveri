with Interfaces;
with SPARK.Big_Integers; use SPARK.Big_Integers;
with SPARK.Containers.Formal.Unbounded_Vectors;
with SPARK.Containers.Functional.Infinite_Sequences;
with SPARK.Containers.Functional.Sets;

package Max_Matching with SPARK_Mode is
   --  Maximum cardinality of a matching in a bipartite graph.

   --  <preamble>
   subtype Usize is Interfaces.Unsigned_64;
   --  The full Verus usize range on a 64-bit target.
   use type Usize;
   package Sizes is new Unsigned_Conversions (Usize);
   --  Mathematical interpretation of machine sizes and vertex indices.
   package Neighbors is new SPARK.Containers.Functional.Infinite_Sequences
     (Element_Type => Usize, Use_Logical_Equality => True);
   --  Mathematical sequences of zero-based right vertices, including
   --  duplicates.
   package Adjacencies is new SPARK.Containers.Formal.Unbounded_Vectors
     (Index_Type => Positive, Element_Type => Neighbors.Sequence,
      "=" => Neighbors."=");
   --  One adjacency vector for each left vertex.
   type Bipartite_Graph is record
      Left_Size : Usize;
      --  Number of left vertices.
      Right_Size : Usize;
      --  Number of right vertices.
      Adj : Adjacencies.Vector;
      --  Left-to-right adjacency lists.
   end record;
   --  Machine-sized metadata and adjacency storage, as in the original graph.
   type Edge is record
      U : Big_Integer;
      --  Zero-based mathematical left endpoint.
      V : Big_Integer;
      --  Zero-based mathematical right endpoint.
   end record;
   --  A pair of mathematical integers.
   package Matchings is new SPARK.Containers.Functional.Sets
     (Element_Type => Edge);
   --  The Verus Set<(int, int)> matching representation.
   subtype Matching is Matchings.Set;
   --  A finite set of edges.
   function Degree (Graph : Bipartite_Graph; U : Positive) return Big_Natural
     is
     (Neighbors.Length (Adjacencies.Element (Graph.Adj, U)))
     with Pre => U <= Adjacencies.Last_Index (Graph.Adj);
   --  Return the length of the adjacency list at storage index U.
   --  @param Graph Vertex identifiers start at zero; adjacency storage starts
   --  at one.
   --  @param U One-based storage row for a left vertex.
   --  @return Mathematical neighbor count for the left vertex at row U.
   function Neighbor
     (Graph : Bipartite_Graph; U : Positive; I : Big_Integer) return Usize is
     (Neighbors.Get (Adjacencies.Element (Graph.Adj, U), I))
     with Pre => U <= Adjacencies.Last_Index (Graph.Adj)
       and then 1 <= I and then I <= Degree (Graph, U);
   --  Return the zero-based right vertex at adjacency position I.
   --  @param Graph Vertex identifiers start at zero; adjacency storage starts
   --  at one.
   --  @param U One-based storage row for a left vertex.
   --  @param I One-based mathematical position within the selected neighbor
   --  sequence.
   --  @return Zero-based right vertex at one-based neighbor position I.
   function Well_Formed (Graph : Bipartite_Graph) return Boolean is
     (Usize (Adjacencies.Last_Index (Graph.Adj)) = Graph.Left_Size
      and then
        (for all U in 1 .. Adjacencies.Last_Index (Graph.Adj) =>
           Degree (Graph, U) <= Sizes.To_Big_Integer (Usize'Last)
           and then
             (for all V of Adjacencies.Element (Graph.Adj, U) =>
                V < Graph.Right_Size)));
   --  Return whether sizes, machine row lengths and targets fit the graph.
   --  @param Graph Vertex identifiers start at zero; adjacency storage starts
   --  at one.
   --  @return True when adjacency lengths match metadata and every right
   --  target is in range.
   function Size_Bounded (Graph : Bipartite_Graph) return Boolean is
     (Graph.Left_Size <= 1000 and then Graph.Right_Size <= 1000);
   --  Return whether both vertex counts satisfy the original safety bound.
   --  @param Graph Vertex identifiers start at zero; adjacency storage starts
   --  at one.
   --  @return True when each side contains at most 1,000 vertices.
   function Has_Edge (Graph : Bipartite_Graph; E : Edge) return Boolean is
     (0 <= E.U
      and then E.U < To_Big_Integer (Adjacencies.Last_Index (Graph.Adj))
      and then
        (for some V of Adjacencies.Element (Graph.Adj, To_Integer (E.U) + 1) =>
           Sizes.To_Big_Integer (V) = E.V))
     with Ghost => SPARKlib_Full;
   --  Return whether an adjacency entry supplies E, the bounded edge witness.
   --  @param Graph Vertex identifiers start at zero; adjacency storage starts
   --  at one.
   --  @param E Mathematical left-right endpoint pair; each side uses
   --  zero-based identifiers.
   --  @return True when E's endpoints are joined by an input adjacency entry.
   function Matching_Valid_Edges
     (Graph : Bipartite_Graph; M : Matching) return Boolean is
     (for all E of M => Has_Edge (Graph, E))
     with Ghost => SPARKlib_Full;
   --  Return whether every matching edge exists in the graph.
   --  @param Graph Vertex identifiers start at zero; adjacency storage starts
   --  at one.
   --  @param M Finite set of left-right edges; the empty set is a matching.
   --  @return True when every edge of M occurs in the input graph.
   function Is_Disjoint (M : Matching) return Boolean is
     (for all E1 of M =>
        (for all E2 of M =>
           (if E1 /= E2 then E1.U /= E2.U and then E1.V /= E2.V)))
     with Ghost => SPARKlib_Full;
   --  Return whether distinct edges share neither endpoint.
   --  @param M Finite set of left-right edges; the empty set is a matching.
   --  @return True when distinct edges have distinct left and right endpoints.
   function Is_Matching
     (Graph : Bipartite_Graph; M : Matching) return Boolean is
     (Matching_Valid_Edges (Graph, M) and then Is_Disjoint (M))
     with Ghost => SPARKlib_Full;
   --  Return whether M is a valid set of disjoint graph edges.
   --  @param Graph Vertex identifiers start at zero; adjacency storage starts
   --  at one.
   --  @param M Finite set of left-right edges; the empty set is a matching.
   --  @return True for input edges sharing no left or right endpoint.
   --  </preamble>

   --  <helpers>
   --  </helpers>
   --  <proofs>
   --  </proofs>

   --  <spec>
   function Max_Bipartite_Matching (Graph : Bipartite_Graph) return Usize
     with Pre => Well_Formed (Graph) and then Size_Bounded (Graph);
   --  Return the maximum matching cardinality, characterized below.
   --  @param Graph Vertex identifiers start at zero; adjacency storage starts
   --  at one.
   --  @return Greatest cardinality of a feasible matching, including zero for
   --  an empty side.
   function Witness_Matching (Graph : Bipartite_Graph) return Matching
     with Ghost => SPARKlib_Full,
       Pre => Well_Formed (Graph) and then Size_Bounded (Graph),
       Post => Is_Matching (Graph, Witness_Matching'Result)
         and then Matchings.Length (Witness_Matching'Result)
           = Sizes.To_Big_Integer (Max_Bipartite_Matching (Graph));
   --  Return a matching attaining the reported cardinality.
   --  @param Graph Vertex identifiers start at zero; adjacency storage starts
   --  at one.
   --  @return A feasible edge set of exactly the reported maximum cardinality.
   procedure Lemma_No_Larger_Matching
     (Graph : Bipartite_Graph; Other : Matching)
     with Ghost => SPARKlib_Full, Always_Terminates,
       Pre => Well_Formed (Graph) and then Size_Bounded (Graph)
         and then Is_Matching (Graph, Other),
       Post => Matchings.Length (Other)
         <= Sizes.To_Big_Integer (Max_Bipartite_Matching (Graph));
   --  Prove the universal upper bound for an arbitrary matching.
   --  @param Graph Vertex identifiers start at zero; adjacency storage starts
   --  at one.
   --  @param Other Arbitrary feasible matching compared with the reported
   --  cardinality.
   --  </spec>
end Max_Matching;

package body Max_Matching with SPARK_Mode is
   --  <code>
   function Max_Bipartite_Matching (Graph : Bipartite_Graph) return Usize is
   begin
      raise Program_Error;
      return 0;
   end Max_Bipartite_Matching;
   function Witness_Matching (Graph : Bipartite_Graph) return Matching is
   begin
      raise Program_Error;
      return Matchings.Empty_Set;
   end Witness_Matching;
   procedure Lemma_No_Larger_Matching
     (Graph : Bipartite_Graph; Other : Matching) is
   begin
      raise Program_Error;
   end Lemma_No_Larger_Matching;
   --  </code>
end Max_Matching;
