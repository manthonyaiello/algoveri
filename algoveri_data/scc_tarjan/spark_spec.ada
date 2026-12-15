with Interfaces;
with SPARK.Big_Integers; use SPARK.Big_Integers;
with SPARK.Containers.Formal.Unbounded_Vectors;
with SPARK.Containers.Functional.Infinite_Sequences;

package Scc_Tarjan with SPARK_Mode is
   --  Strongly connected components of a directed graph.

   --  The component function, path witness and maximality lemma terminate.

   --  <preamble>
   subtype Usize is Interfaces.Unsigned_64;
   --  The full 64-bit Verus usize range.
   use type Usize;
   package Vertices is new SPARK.Containers.Formal.Unbounded_Vectors
     (Index_Type => Positive, Element_Type => Usize);
   --  One-based storage for zero-based vertex numbers.
   package Vertex_Lists is new SPARK.Containers.Formal.Unbounded_Vectors
     (Index_Type => Positive, Element_Type => Vertices.Vector,
      "=" => Vertices."=");
   --  Adjacency lists and returned component lists.
   type Graph is record
      Adj : Vertex_Lists.Vector;
      --  Outgoing targets for each vertex.
   end record;
   --  A directed graph with one adjacency list per vertex.
   package Paths is new SPARK.Containers.Functional.Infinite_Sequences
     (Element_Type => Usize, Use_Logical_Equality => True);
   --  Unbounded sequences of zero-based vertices, indexed from one.
   function Size (G : Graph) return Natural is
     (Vertex_Lists.Last_Index (G.Adj));
   --  Return the number of vertices in G.
   --  @param G Vertex identifiers start at zero; adjacency storage starts at
   --  one.
   --  @return Adjacency storage length; isolated vertices have their own rows.
   function Degree (G : Graph; U : Positive) return Natural is
     (Vertices.Last_Index (Vertex_Lists.Element (G.Adj, U)))
     with Pre => U <= Size (G);
   --  Return the length of the adjacency list at storage index U.
   --  @param G Vertex identifiers start at zero; adjacency storage starts at
   --  one.
   --  @param U One-based adjacency storage row.
   --  @return Number of outgoing targets in one-based storage row U.
   function Target (G : Graph; U, I : Positive) return Usize is
     (Vertices.Element (Vertex_Lists.Element (G.Adj, U), I))
     with Pre => U <= Size (G) and then I <= Degree (G, U);
   --  Return the zero-based target of the I-th edge stored at U.
   --  @param G Vertex identifiers start at zero; adjacency storage starts at
   --  one.
   --  @param U One-based adjacency storage row.
   --  @param I One-based position in row U.
   --  @return Zero-based vertex identifier at position I in storage row U.
   function Well_Formed (G : Graph) return Boolean is
     (for all U in 1 .. Size (G) =>
        (for all I in 1 .. Degree (G, U) =>
           Target (G, U, I) < Usize (Size (G))));
   --  Return whether every edge target is a vertex of G.
   --  @param G Vertex identifiers start at zero; adjacency storage starts at
   --  one.
   --  @return True when every stored target names a graph vertex.
   function Contains (List : Vertices.Vector; V : Usize) return Boolean is
     (for some I in 1 .. Vertices.Last_Index (List) =>
        Vertices.Element (List, I) = V);
   --  Return whether List contains V, allowing repeated entries.
   --  @param List One-based vector of vertex identifiers; repeated entries are
   --  permitted.
   --  @param V Zero-based graph vertex identifier.
   --  @return True when at least one entry of List equals V.
   function Has_Edge (G : Graph; U, V : Usize) return Boolean is
     (U < Usize (Size (G))
      and then Contains (Vertex_Lists.Element (G.Adj, Natural (U) + 1), V));
   --  Return whether an outgoing edge from U has target V.
   --  @param G Vertex identifiers start at zero; adjacency storage starts at
   --  one.
   --  @param U Zero-based graph vertex, except when a one-based storage row is
   --  required.
   --  @param V Zero-based graph vertex identifier.
   --  @return True when the requested outgoing edge exists.
   function Path_Valid (G : Graph; P : Paths.Sequence) return Boolean is
     (for all I in P =>
        (if I < Paths.Last (P) then
           Has_Edge (G, Paths.Get (P, I), Paths.Get (P, I + 1))))
     with Ghost;
   --  Return whether each consecutive pair of vertices is an edge.
   --  @param G Vertex identifiers start at zero; adjacency storage starts at
   --  one.
   --  @param P Vertex sequence in path order.
   --  @return True when every consecutive pair is an edge; empty paths satisfy
   --  it.
   function Is_Path (G : Graph; P : Paths.Sequence) return Boolean is
     (Paths.Length (P) > 0 and then Path_Valid (G, P)) with Ghost;
   --  Return whether P is a nonempty valid path, including singleton paths.
   --  @param G Vertex identifiers start at zero; adjacency storage starts at
   --  one.
   --  @param P Vertex sequence in path order.
   --  @return True for a nonempty sequence whose consecutive vertices are
   --  adjacent.
   function Member
     (Sccs : Vertex_Lists.Vector; I : Positive; V : Usize) return Boolean is
     (Contains (Vertex_Lists.Element (Sccs, I), V))
     with Pre => I <= Vertex_Lists.Last_Index (Sccs);
   --  Return whether component I contains V.
   --  @param Sccs One-based list of component vectors, each storing zero-based
   --  vertices.
   --  @param I One-based component index in Sccs.
   --  @param V Zero-based graph vertex identifier.
   --  @return True when component I contains V, allowing repeated entries
   --  within that vector.
   function Partition (G : Graph; Sccs : Vertex_Lists.Vector) return Boolean is
     ((for all U in 1 .. Size (G) =>
         (for some I in 1 .. Vertex_Lists.Last_Index (Sccs) =>
            Member (Sccs, I, Usize (U - 1))))
      and then
        (for all I in 1 .. Vertex_Lists.Last_Index (Sccs) =>
           (for all J in 1 .. Vertex_Lists.Last_Index (Sccs) =>
              (if I /= J then
                 (for all K in 1 .. Vertices.Last_Index
                    (Vertex_Lists.Element (Sccs, I)) =>
                    not Member
                      (Sccs, J, Vertices.Element
                         (Vertex_Lists.Element (Sccs, I), K)))))));
   --  Return whether components are pairwise disjoint and cover every vertex.
   --  @param G Vertex identifiers start at zero; adjacency storage starts at
   --  one.
   --  @param Sccs One-based list of component vectors, each storing zero-based
   --  vertices.
   --  @return True when every graph vertex belongs to exactly one component.
   function Components_Valid
     (G : Graph; Sccs : Vertex_Lists.Vector) return Boolean is
     (for all I in 1 .. Vertex_Lists.Last_Index (Sccs) =>
        Vertices.Last_Index (Vertex_Lists.Element (Sccs, I)) > 0
        and then
          (for all K in 1 .. Vertices.Last_Index
             (Vertex_Lists.Element (Sccs, I)) =>
             Vertices.Element (Vertex_Lists.Element (Sccs, I), K)
               < Usize (Size (G))));
   --  Return whether every component is nonempty and contains only vertices.
   --  @param G Vertex identifiers start at zero; adjacency storage starts at
   --  one.
   --  @param Sccs One-based list of component vectors, each storing zero-based
   --  vertices.
   --  @return True for nonempty component vectors containing only in-range
   --  vertices.
   --  </preamble>

   --  <helpers>
   --  </helpers>
   --  <proofs>
   --  </proofs>

   --  <spec>
   function Find_Sccs (G : Graph) return Vertex_Lists.Vector
     with Pre => Well_Formed (G) and then Size (G) <= 1000,
       Post => Partition (G, Find_Sccs'Result)
         and then Components_Valid (G, Find_Sccs'Result);
   --  Return a partition into strongly connected components. Witness_Path
   --  supplies internal reachability; Lemma_Maximal forbids a cycle between
   --  distinct components.
   --  @param G Vertex identifiers start at zero; adjacency storage starts at
   --  one.
   --  @return A partition whose components are internally reachable and
   --  maximal.

   function Witness_Path
     (G : Graph; I : Positive; U, V : Usize) return Paths.Sequence
     with Ghost,
       Pre => Well_Formed (G) and then Size (G) <= 1000
         and then I <= Vertex_Lists.Last_Index (Find_Sccs (G))
         and then Member (Find_Sccs (G), I, U)
         and then Member (Find_Sccs (G), I, V),
       Post => Is_Path (G, Witness_Path'Result)
         and then Paths.Get (Witness_Path'Result, 1) = U
         and then Paths.Get
           (Witness_Path'Result, Paths.Last (Witness_Path'Result)) = V;
   --  Return a path from any member U to any member V of component I.
   --  @param G Vertex identifiers start at zero; adjacency storage starts at
   --  one.
   --  @param I One-based component index in Find_Sccs (G).
   --  @param U Zero-based graph vertex, except when a one-based storage row is
   --  required.
   --  @param V Zero-based graph vertex identifier.
   --  @return A nonempty directed path from U to V within their common
   --  component.

   procedure Lemma_Maximal
     (G : Graph; I, J : Positive; P, Q : Paths.Sequence)
     with Ghost, Always_Terminates,
       Pre => Well_Formed (G) and then Size (G) <= 1000
         and then I <= Vertex_Lists.Last_Index (Find_Sccs (G))
         and then J <= Vertex_Lists.Last_Index (Find_Sccs (G))
         and then I /= J
         and then Is_Path (G, P) and then Paths.Length (Q) > 0
         and then Member (Find_Sccs (G), I, Paths.Get (P, 1))
         and then Member
           (Find_Sccs (G), J, Paths.Get (P, Paths.Last (P)))
         and then Member (Find_Sccs (G), J, Paths.Get (Q, 1))
         and then Member
           (Find_Sccs (G), I, Paths.Get (Q, Paths.Last (Q))),
       Post => not Path_Valid (G, Q);
   --  Prove that after a path from component I to distinct component J,
   --  no sequence from any member of J to any member of I is a valid path.
   --  @param G Vertex identifiers start at zero; adjacency storage starts at
   --  one.
   --  @param I One-based source component index in Find_Sccs (G).
   --  @param J One-based index of a component distinct from I.
   --  @param P Vertex sequence in path order.
   --  @param Q Arbitrary proposed return path from component J to component I.
   --  </spec>
end Scc_Tarjan;

package body Scc_Tarjan with SPARK_Mode is
   --  <code>
   function Find_Sccs (G : Graph) return Vertex_Lists.Vector is
   begin
      raise Program_Error;
      return Vertex_Lists.Empty_Vector;
   end Find_Sccs;

   function Witness_Path
     (G : Graph; I : Positive; U, V : Usize) return Paths.Sequence is
   begin
      raise Program_Error;
      return Paths.Empty_Sequence;
   end Witness_Path;

   procedure Lemma_Maximal
     (G : Graph; I, J : Positive; P, Q : Paths.Sequence) is
   begin
      raise Program_Error;
   end Lemma_Maximal;
   --  </code>
end Scc_Tarjan;
