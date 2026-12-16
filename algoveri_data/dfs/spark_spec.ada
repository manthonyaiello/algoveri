with Interfaces;
with SPARK.Big_Integers; use SPARK.Big_Integers;
with SPARK.Containers.Functional.Infinite_Sequences;

package Dfs with SPARK_Mode is
   --  Reachability in a directed adjacency-list graph.

   --  <preamble>
   subtype Usize is Interfaces.Unsigned_64;
   --  The full 64-bit machine vertex range.
   use type Usize;
   type Count is range 0 .. 2 ** 64 - 1;
   --  Counts and one-based storage indices covering every machine length.
   subtype Index is Count range 1 .. Count'Last;
   --  A positive storage index.
   package Counts is new Signed_Conversions (Count);
   --  Mathematical interpretation of storage counts.
   package Vertices is new SPARK.Containers.Functional.Infinite_Sequences
     (Element_Type => Usize, Use_Logical_Equality => True);
   --  Vertex sequences, indexed from one, also used for mathematical paths.
   package Adjacencies is new SPARK.Containers.Functional.Infinite_Sequences
     (Element_Type => Vertices.Sequence, "=" => Vertices."=");
   --  Sequences of outgoing adjacency sequences.
   type Graph is record
      Adj : Adjacencies.Sequence;
      --  One outgoing adjacency sequence per vertex.
   end record;
   --  A directed graph with zero-based vertices.
   function Machine_Sized (G : Graph) return Boolean is
     (Adjacencies.Length (G.Adj) <= Counts.To_Big_Integer (Count'Last)
      and then (for all U in G.Adj =>
         Vertices.Length (Adjacencies.Get (G.Adj, U))
           <= Counts.To_Big_Integer (Count'Last)));
   --  Return whether adjacency lengths fit the original machine Vec lengths.
   --  @param G Vertex identifiers start at zero; adjacency storage starts at
   --  one.
   --  @return True when graph and adjacency lengths fit the machine index
   --  range.
   function Size (G : Graph) return Count is
     (Counts.From_Big_Integer (Adjacencies.Length (G.Adj)))
     with Pre => Machine_Sized (G);
   --  Return the graph's number of vertices.
   --  @param G Vertex identifiers start at zero; adjacency storage starts at
   --  one.
   --  @return Length of G.Adj; isolated vertices have their own rows.
   function Out_Degree (G : Graph; U : Index) return Count is
     (Counts.From_Big_Integer
        (Vertices.Length (Adjacencies.Get (G.Adj, Counts.To_Big_Integer (U)))))
     with Pre => Machine_Sized (G) and then U <= Size (G);
   --  Return the number of outgoing edges at storage index U.
   --  @param G Vertex identifiers start at zero; adjacency storage starts at
   --  one.
   --  @param U One-based adjacency storage row.
   --  @return Number of edges in storage row U.
   function Edge_At (G : Graph; U, I : Index) return Usize is
     (Vertices.Get
        (Adjacencies.Get (G.Adj, Counts.To_Big_Integer (U)),
         Counts.To_Big_Integer (I)))
     with Pre => Machine_Sized (G) and then U <= Size (G)
       and then I <= Out_Degree (G, U);
   --  Return the zero-based target of outgoing edge I at storage index U.
   --  @param G Vertex identifiers start at zero; adjacency storage starts at
   --  one.
   --  @param U One-based adjacency storage row.
   --  @param I One-based position within the selected edge row.
   --  @return Edge entry at one-based position I in storage row U.
   function Well_Formed (G : Graph) return Boolean is
     (Machine_Sized (G) and then
        (for all U in Index range 1 .. Size (G) =>
           (for all I in Index range 1 .. Out_Degree (G, U) =>
              Edge_At (G, U, I) < Usize (Size (G)))));
   --  Return whether adjacency lengths fit machine bounds and every target
   --  denotes a graph vertex.
   --  @param G Vertex identifiers start at zero; adjacency storage starts at
   --  one.
   --  @return True for machine-sized adjacency storage with every stored
   --  target in range.
   function Has_Edge (G : Graph; U, V : Usize) return Boolean is
     (U < Usize (Size (G)) and then
        (for some I in Index range 1 .. Out_Degree (G, Count (U) + 1) =>
           Edge_At (G, Count (U) + 1, I) = V))
     with Ghost, Pre => Machine_Sized (G);
   --  Return whether an edge from U to V occurs in the adjacency list.
   --  @param G Vertex identifiers start at zero; adjacency storage starts at
   --  one.
   --  @param U Zero-based source vertex of the edge.
   --  @param V Zero-based destination vertex.
   --  @return True when the requested outgoing edge exists.
   function Is_Path (G : Graph; P : Vertices.Sequence) return Boolean is
     (Vertices.Length (P) > 0 and then
        (for all I in P =>
           (if I < Vertices.Last (P) then
              Has_Edge (G, Vertices.Get (P, I), Vertices.Get (P, I + 1)))))
     with Ghost, Pre => Machine_Sized (G);
   --  Return whether P is nonempty and every consecutive pair is an edge.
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
   function Dfs_Check_Reachability
     (G : Graph; Start, Target : Usize) return Boolean
     with Pre => Well_Formed (G)
       and then Start < Usize (Size (G))
       and then Target < Usize (Size (G));
   --  Return whether a path exists from Start to Target, as specified by
   --  Witness_Path and Lemma_Reachable below.
   --  @param G Vertex identifiers start at zero; adjacency storage starts at
   --  one.
   --  @param Start Zero-based source vertex.
   --  @param Target Zero-based destination vertex.
   --  @return True exactly when Target is reachable from Start.

   function Witness_Path
     (G : Graph; Start, Target : Usize) return Vertices.Sequence
     with Ghost,
       Pre => Well_Formed (G)
         and then Start < Usize (Size (G))
         and then Target < Usize (Size (G))
         and then Dfs_Check_Reachability (G, Start, Target),
       Post => Is_Path (G, Witness_Path'Result)
         and then Vertices.Get (Witness_Path'Result, 1) = Start
         and then Vertices.Get
           (Witness_Path'Result, Vertices.Last (Witness_Path'Result)) = Target;
   --  Supply a path whenever reachability returns True.
   --  @param G Vertex identifiers start at zero; adjacency storage starts at
   --  one.
   --  @param Start Zero-based source vertex.
   --  @param Target Zero-based destination vertex.
   --  @return A nonempty vertex sequence beginning at Start and ending at
   --  Target.

   procedure Lemma_Reachable
     (G : Graph; Start, Target : Usize; P : Vertices.Sequence)
     with Ghost, Always_Terminates,
       Pre => Well_Formed (G)
         and then Start < Usize (Size (G))
         and then Target < Usize (Size (G))
         and then Is_Path (G, P)
         and then Vertices.Get (P, 1) = Start
         and then Vertices.Get (P, Vertices.Last (P)) = Target,
       Post => Dfs_Check_Reachability (G, Start, Target);
   --  Prove that every path from Start to Target makes the result True.
   --  @param G Vertex identifiers start at zero; adjacency storage starts at
   --  one.
   --  @param Start Zero-based source vertex.
   --  @param Target Zero-based destination vertex.
   --  @param P Vertex sequence in path order.
   --  </spec>
end Dfs;
package body Dfs with SPARK_Mode is
   --  <code>
   function Dfs_Check_Reachability
     (G : Graph; Start, Target : Usize) return Boolean is
   begin
      raise Program_Error;
      return False;
   end Dfs_Check_Reachability;

   function Witness_Path
     (G : Graph; Start, Target : Usize) return Vertices.Sequence is
   begin
      raise Program_Error;
      return Vertices.Empty_Sequence;
   end Witness_Path;

   procedure Lemma_Reachable
     (G : Graph; Start, Target : Usize; P : Vertices.Sequence) is
   begin
      raise Program_Error;
   end Lemma_Reachable;
   --  </code>
end Dfs;
