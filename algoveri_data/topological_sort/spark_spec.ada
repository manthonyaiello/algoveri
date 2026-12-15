with Interfaces;
with SPARK.Big_Integers; use SPARK.Big_Integers;
with SPARK.Containers.Functional.Vectors;
with SPARK.Containers.Functional.Infinite_Sequences;

package Topological_Sort with SPARK_Mode is
   --  Topological ordering of a directed graph, or a cycle certificate.

   --  The ordering function, cycle witness and ghost lemma terminate.

   --  <preamble>
   subtype Usize is Interfaces.Unsigned_64;
   --  The full machine-sized vertex domain of Verus usize.
   use type Usize;
   type Count is range 0 .. 2 ** 64 - 1;
   --  Vector lengths and one-based storage indices, including usize::MAX.
   subtype Position is Count range 1 .. Count'Last;
   --  A nonempty vector's storage index.
   package Vertices is new SPARK.Containers.Functional.Vectors
     (Index_Type => Position, Element_Type => Usize,
      Use_Logical_Equality => True);
   --  SPARKlib vectors of zero-based machine vertices.
   package Adjacencies is new SPARK.Containers.Functional.Vectors
     (Index_Type => Position, Element_Type => Vertices.Sequence,
      "=" => Vertices."=", Use_Logical_Equality => True);
   --  SPARKlib vectors of adjacency vectors.
   type Graph is record
      Adj : Adjacencies.Sequence;
      --  One outgoing adjacency vector per vertex.
   end record;
   --  A directed graph; repeated edges are permitted.
   package Paths is new SPARK.Containers.Functional.Infinite_Sequences
     (Element_Type => Usize, Use_Logical_Equality => True);
   --  Mathematical paths with arbitrary finite length.
   function Size (G : Graph) return Count is
     (Adjacencies.Last (G.Adj));
   --  Return the number of vertices.
   --  @param G Vertex identifiers start at zero; adjacency storage starts at
   --  one.
   --  @return Adjacency storage length; isolated vertices have their own rows.
   function Well_Formed (G : Graph) return Boolean is
     (for all U in 1 .. Size (G) =>
        (for all I in 1 .. Vertices.Last (Adjacencies.Get (G.Adj, U)) =>
           Vertices.Get (Adjacencies.Get (G.Adj, U), I) < Usize (Size (G))));
   --  Return whether every adjacency entry names a graph vertex.
   --  @param G Vertex identifiers start at zero; adjacency storage starts at
   --  one.
   --  @return True when every stored target names a graph vertex.
   function Has_Edge (G : Graph; U, V : Usize) return Boolean is
     (U < Usize (Size (G)) and then
        (for some I in
           1 .. Vertices.Last (Adjacencies.Get (G.Adj, Count (U) + 1)) =>
           Vertices.Get (Adjacencies.Get (G.Adj, Count (U) + 1), I) = V))
     with Ghost;
   --  Return whether an adjacency entry gives the directed edge U to V.
   --  @param G Vertex identifiers start at zero; adjacency storage starts at
   --  one.
   --  @param U Zero-based source vertex of the edge.
   --  @param V Zero-based destination vertex.
   --  @return True when the requested outgoing edge exists.
   function Is_Path (G : Graph; P : Paths.Sequence) return Boolean is
     (Paths.Length (P) > 0 and then
        (for all I in P =>
           (if I < Paths.Last (P) then
              Has_Edge (G, Paths.Get (P, I), Paths.Get (P, I + 1)))))
     with Ghost;
   --  Return whether P is nonempty and consecutive entries are connected.
   --  @param G Vertex identifiers start at zero; adjacency storage starts at
   --  one.
   --  @param P Vertex sequence in path order.
   --  @return True for a nonempty sequence whose consecutive vertices are
   --  adjacent.
   function Is_Cycle (G : Graph; P : Paths.Sequence) return Boolean is
     (Is_Path (G, P) and then Paths.Length (P) > 1 and then
        Paths.Get (P, 1) = Paths.Get (P, Paths.Last (P)))
     with Ghost;
   --  Return whether P is a closed directed path with at least one edge.
   --  @param G Vertex identifiers start at zero; adjacency storage starts at
   --  one.
   --  @param P Vertex sequence in path order.
   --  @return True for a closed directed path containing at least one edge.
   type Optional_Order (Present : Boolean := False) is record
      case Present is
         when True =>
            Order : Vertices.Sequence;
            --  A permutation of all vertices with no backward edges.
         when False => null;
      end case;
   end record;
   --  An optional topological ordering.
   --  @field Present True when Order is available.
   function Is_Topological_Ordering
     (G : Graph; Order : Vertices.Sequence) return Boolean is
     (Vertices.Last (Order) = Size (G)
      and then (for all V in 1 .. Size (G) =>
        (for some I in 1 .. Vertices.Last (Order) =>
           Vertices.Get (Order, I) = Usize (V - 1)))
      and then (for all I in 1 .. Vertices.Last (Order) =>
        (for all J in 1 .. I - 1 =>
           Vertices.Get (Order, I) /= Vertices.Get (Order, J)))
      and then (for all I in 1 .. Vertices.Last (Order) =>
        (for all J in 1 .. I - 1 =>
           not Has_Edge
             (G, Vertices.Get (Order, I), Vertices.Get (Order, J)))))
     with Ghost;
   --  Return whether Order contains each vertex once and has no backward edge.
   --  @param G Vertex identifiers start at zero; adjacency storage starts at
   --  one.
   --  @param Order Zero-based vertex identifiers listed at one-based sequence
   --  positions.
   --  @return True when Order lists every graph vertex once and no edge joins
   --  a later entry to an earlier one.
   --  </preamble>

   --  <helpers>
   --  </helpers>
   --  <proofs>
   --  </proofs>

   --  <spec>
   function Sort (G : Graph) return Optional_Order
     with Pre => Well_Formed (G),
       Post => (if Sort'Result.Present then
         Is_Topological_Ordering (G, Sort'Result.Order));
   --  Return an ordering exactly when the graph is acyclic.
   --  @param G Vertex identifiers start at zero; adjacency storage starts at
   --  one.
   --  @return A valid vertex ordering, or an absent ordering when a cycle
   --  exists.

   function Witness_Cycle (G : Graph) return Paths.Sequence
     with Ghost,
       Pre => Well_Formed (G) and then not Sort (G).Present,
       Post => Is_Cycle (G, Witness_Cycle'Result);
   --  Supply the existential cycle when Sort returns None.
   --  @param G Vertex identifiers start at zero; adjacency storage starts at
   --  one.
   --  @return A closed directed path containing at least one edge.

   procedure Lemma_No_Cycle (G : Graph; P : Paths.Sequence)
     with Ghost, Always_Terminates,
       Pre => Well_Formed (G) and then Sort (G).Present,
       Post => not Is_Cycle (G, P);
   --  Exclude each arbitrary path as a cycle when Sort returns Some.
   --  @param G Vertex identifiers start at zero; adjacency storage starts at
   --  one.
   --  @param P Vertex sequence in path order.
   --  </spec>
end Topological_Sort;

package body Topological_Sort with SPARK_Mode is
   --  <code>
   function Sort (G : Graph) return Optional_Order is
   begin
      raise Program_Error;
      return (Present => False);
   end Sort;

   function Witness_Cycle (G : Graph) return Paths.Sequence is
   begin
      raise Program_Error;
      return Paths.Empty_Sequence;
   end Witness_Cycle;

   procedure Lemma_No_Cycle (G : Graph; P : Paths.Sequence) is
   begin
      raise Program_Error;
   end Lemma_No_Cycle;
   --  </code>
end Topological_Sort;
