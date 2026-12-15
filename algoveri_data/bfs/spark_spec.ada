with Interfaces;
with SPARK.Big_Integers; use SPARK.Big_Integers;
with SPARK.Containers.Formal.Unbounded_Vectors;
with SPARK.Containers.Functional.Vectors;
with SPARK.Containers.Functional.Infinite_Sequences;

package BFS with SPARK_Mode is
   --  Minimum hop count between two vertices of a directed graph.

   --  <preamble>
   subtype Usize is Interfaces.Unsigned_64;
   --  The full 64-bit machine vertex-index and distance range.
   use type Usize;
   package Integers is new Unsigned_Conversions (Usize);
   --  Mathematical interpretation of unsigned machine integers.
   type Edge_Index is range 1 .. 2 ** 64 - 1;
   --  One-based positions supporting every usize-length adjacency row.
   subtype Edge_Count is Edge_Index'Base range 0 .. Edge_Index'Last;
   --  Row lengths, including the empty-row length.
   package Edges is new SPARK.Containers.Functional.Vectors
     (Index_Type => Edge_Index, Element_Type => Usize,
      Use_Logical_Equality => True);
   --  Outgoing zero-based destinations, including repeated destinations.
   package Adjacencies is new SPARK.Containers.Formal.Unbounded_Vectors
     (Index_Type => Positive, Element_Type => Edges.Sequence, "=" =>
       Edges."=");
   --  One-based adjacency storage for zero-based graph vertices.
   type Graph is record
      Adj : Adjacencies.Vector;
      --  Outgoing adjacency vectors.
   end record;
   --  A directed graph whose vertex count is the adjacency vector length.
   type Optional_Distance (Present : Boolean := False) is record
      case Present is
         when True =>
            Distance : Usize;
            --  Number of edges in a shortest path.
         when False => null;
      end case;
   end record;
   --  Some(distance) or None, preserving the option distinction.
   --  @field Present True when Distance is available.
   package Paths is new SPARK.Containers.Functional.Infinite_Sequences
     (Element_Type => Usize, Use_Logical_Equality => True);
   --  Unbounded sequences of zero-based vertices, indexed from one.

   function Size (G : Graph) return Natural is
     (Adjacencies.Last_Index (G.Adj));
   --  Return the number of vertices.
   --  @param G Vertex identifiers start at zero; adjacency storage starts at
   --  one.
   --  @return Length of G.Adj; isolated vertices have their own rows.
   function Out_Degree (G : Graph; U : Positive) return Edge_Count is
     (Edges.Last (Adjacencies.Element (G.Adj, U)))
     with Pre => U <= Size (G);
   --  Return the number of edges at storage index U.
   --  @param G Vertex identifiers start at zero; adjacency storage starts at
   --  one.
   --  @param U One-based adjacency storage row.
   --  @return Number of edges in storage row U.
   function Edge_At (G : Graph; U : Positive; I : Edge_Index) return Usize is
     (Edges.Get (Adjacencies.Element (G.Adj, U), I))
     with Pre => U <= Size (G) and then I <= Out_Degree (G, U);
   --  Return the I-th destination at storage index U.
   --  @param G Vertex identifiers start at zero; adjacency storage starts at
   --  one.
   --  @param U One-based adjacency storage row.
   --  @param I One-based position within the selected edge row.
   --  @return Edge entry at one-based position I in storage row U.
   function Well_Formed (G : Graph) return Boolean is
     (for all U in 1 .. Size (G) =>
        (for all I in 1 .. Out_Degree (G, U) =>
           Edge_At (G, U, I) < Usize (Size (G))));
   --  Return whether every edge destination is a graph vertex.
   --  @param G Vertex identifiers start at zero; adjacency storage starts at
   --  one.
   --  @return True when every stored target names a graph vertex.
   function Has_Edge (G : Graph; U, V : Usize) return Boolean is
     (U < Usize (Size (G))
      and then
        (for some I in 1 .. Out_Degree (G, Natural (U) + 1) =>
           Edge_At (G, Natural (U) + 1, I) = V))
     with Ghost;
   --  Return whether U has an edge to V.
   --  @param G Vertex identifiers start at zero; adjacency storage starts at
   --  one.
   --  @param U Zero-based source vertex of the edge.
   --  @param V Zero-based destination vertex.
   --  @return True when the requested outgoing edge exists.
   function Is_Path (G : Graph; P : Paths.Sequence) return Boolean is
     (Paths.Length (P) > 0
      and then
        (for all I in P =>
           (if I < Paths.Last (P) then
              Has_Edge (G, Paths.Get (P, I), Paths.Get (P, I + 1)))))
     with Ghost;
   --  Return whether P is nonempty and each vertex has an edge to the next.
   --  @param G Vertex identifiers start at zero; adjacency storage starts at
   --  one.
   --  @param P Vertex sequence in path order.
   --  @return True for a nonempty sequence whose consecutive vertices are
   --  adjacent.
   --  </preamble>

   --  <helpers>
   --  </helpers>
   --  <proofs>
   --  </proofs>

   --  <spec>
   function BFS_Shortest_Path
     (G : Graph; Start, Target : Usize) return Optional_Distance
     with Pre => Well_Formed (G) and then Size (G) <= 10_000
         and then Start < Usize (Size (G))
         and then Target < Usize (Size (G));
   --  Return the minimum hop count from Start to Target, or None when
   --  unreachable, as specified by Witness_Path and Lemma_No_Shorter.
   --  @param G Vertex identifiers start at zero; adjacency storage starts at
   --  one.
   --  @param Start Zero-based source vertex.
   --  @param Target Zero-based destination vertex.
   --  @return Minimum hop count, or an absent distance when Target is
   --  unreachable.

   function Witness_Path
     (G : Graph; Start, Target : Usize) return Paths.Sequence
     with Ghost,
       Pre => Well_Formed (G) and then Size (G) <= 10_000
         and then Start < Usize (Size (G))
         and then Target < Usize (Size (G))
         and then BFS_Shortest_Path (G, Start, Target).Present,
       Post => Is_Path (G, Witness_Path'Result)
         and then Paths.Get (Witness_Path'Result, 1) = Start
         and then Paths.Get
           (Witness_Path'Result, Paths.Last (Witness_Path'Result)) = Target
         and then Paths.Length (Witness_Path'Result)
           = Integers.To_Big_Integer
               (BFS_Shortest_Path (G, Start, Target).Distance) + 1;
   --  Return a path attaining every reported distance.
   --  @param G Vertex identifiers start at zero; adjacency storage starts at
   --  one.
   --  @param Start Zero-based source vertex.
   --  @param Target Zero-based destination vertex.
   --  @return A nonempty path attaining the reported distance.

   procedure Lemma_No_Shorter
     (G : Graph; Start, Target : Usize; P : Paths.Sequence)
     with Ghost,
       Always_Terminates,
       Pre => Well_Formed (G) and then Size (G) <= 10_000
         and then Start < Usize (Size (G))
         and then Target < Usize (Size (G))
         and then Is_Path (G, P)
         and then Paths.Get (P, 1) = Start
         and then Paths.Get (P, Paths.Last (P)) = Target,
       Post => BFS_Shortest_Path (G, Start, Target).Present
         and then Paths.Length (P)
           >= Integers.To_Big_Integer
                (BFS_Shortest_Path (G, Start, Target).Distance) + 1;
   --  Prove that every path from Start to Target is at least as long as
   --  the reported distance, and that a None result rules out every path.
   --  @param G Vertex identifiers start at zero; adjacency storage starts at
   --  one.
   --  @param Start Zero-based source vertex.
   --  @param Target Zero-based destination vertex.
   --  @param P Vertex sequence in path order.
   --  </spec>
end BFS;
package body BFS with SPARK_Mode is
   --  <code>
   function BFS_Shortest_Path
     (G : Graph; Start, Target : Usize) return Optional_Distance is
   begin
      raise Program_Error;
      return (Present => False);
   end BFS_Shortest_Path;

   function Witness_Path
     (G : Graph; Start, Target : Usize) return Paths.Sequence is
   begin
      raise Program_Error;
      return Paths.Empty_Sequence;
   end Witness_Path;

   procedure Lemma_No_Shorter
     (G : Graph; Start, Target : Usize; P : Paths.Sequence) is
   begin
      raise Program_Error;
   end Lemma_No_Shorter;
   --  </code>
end BFS;
