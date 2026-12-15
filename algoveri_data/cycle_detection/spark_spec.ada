with Interfaces;
with SPARK.Big_Integers; use SPARK.Big_Integers;
with SPARK.Containers.Functional.Vectors;
with SPARK.Containers.Functional.Infinite_Sequences;

package Cycle_Detection with SPARK_Mode is
   --  Detection of directed cycles, including self-loops.

   --  Functions require termination implicitly. Acceptance also requires
   --  termination of every ghost lemma and every candidate helper.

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
   --  @return Length of G.Adj; isolated vertices have their own rows.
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
        (for some I in 1 .. Vertices.Last (Adjacencies.Get (G.Adj, Count (U)
          + 1)) =>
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
   --  </preamble>

   --  <helpers>
   --  </helpers>
   --  <proofs>
   --  </proofs>

   --  <spec>
   function Has_Cycle (G : Graph) return Boolean
     with Pre => Well_Formed (G);
   --  Return whether the graph contains a cycle, as specified below.
   --  @param G Vertex identifiers start at zero; adjacency storage starts at
   --  one.
   --  @return True exactly when a directed cycle exists.

   function Witness_Cycle (G : Graph) return Paths.Sequence
     with Ghost,
       Pre => Well_Formed (G) and then Has_Cycle (G),
       Post => Is_Cycle (G, Witness_Cycle'Result);
   --  Supply the existential cycle when Has_Cycle is true.
   --  @param G Vertex identifiers start at zero; adjacency storage starts at
   --  one.
   --  @return A closed directed path containing at least one edge.

   procedure Lemma_No_Cycle (G : Graph; P : Paths.Sequence)
     with Ghost, Always_Terminates,
       Pre => Well_Formed (G) and then not Has_Cycle (G),
       Post => not Is_Cycle (G, P);
   --  Exclude each arbitrary path as a cycle when Has_Cycle is false.
   --  @param G Vertex identifiers start at zero; adjacency storage starts at
   --  one.
   --  @param P Vertex sequence in path order.
   --  </spec>
end Cycle_Detection;
package body Cycle_Detection with SPARK_Mode is
   --  <code>
   function Has_Cycle (G : Graph) return Boolean is
   begin
      raise Program_Error;
      return False;
   end Has_Cycle;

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
end Cycle_Detection;
