with Interfaces;
with SPARK.Big_Integers; use SPARK.Big_Integers;
with SPARK.Containers.Functional.Vectors;
with SPARK.Containers.Functional.Infinite_Sequences;

package Bipartite_Check with SPARK_Mode is
   --  Two-coloring of a directed adjacency-list graph.

   --  Functions terminate implicitly; the ghost lemma requires termination.

   --  <preamble>
   subtype Usize is Interfaces.Unsigned_64;
   --  Machine-sized zero-based vertex identifiers.
   use type Usize;
   type Index is range 1 .. 2 ** 64 - 1;
   --  One-based storage spanning every machine-sized vector length.
   package Counts is new Signed_Conversions (Index'Base);
   --  Mathematical interpretation of storage lengths and indices.
   package Vertices is new SPARK.Containers.Functional.Vectors
     (Index_Type => Index, Element_Type => Usize, Use_Logical_Equality =>
       True);
   --  An adjacency list of zero-based vertex identifiers.
   package Adjacencies is new SPARK.Containers.Functional.Vectors
     (Index_Type => Index, Element_Type => Vertices.Sequence, "=" =>
       Vertices."=",
      Use_Logical_Equality => True);
   --  One adjacency list per vertex.
   type Graph is record
      Adj : Adjacencies.Sequence;
      --  Outgoing adjacency lists.
   end record;
   --  A graph with vertices numbered from zero.
   package Colorings is new SPARK.Containers.Functional.Infinite_Sequences
     (Element_Type => Boolean, Use_Logical_Equality => True);
   --  Unbounded Boolean sequences in vertex order.
   type Optional_Coloring (Present : Boolean := False) is record
      case Present is
         when True =>
            Colors : Colorings.Sequence;
            --  A returned two-coloring.
         when False => null;
      end case;
   end record;
   --  An optional vertex coloring.
   --  @field Present True when Colors is available.
   function Size (G : Graph) return Adjacencies.Extended_Index is
     (Adjacencies.Last (G.Adj));
   --  Return the vertex count.
   --  @param G Vertex identifiers start at zero; adjacency storage starts at
   --  one.
   --  @return Length of G.Adj; isolated vertices have their own rows.
   function Well_Formed (G : Graph) return Boolean is
     (for all U in 1 .. Size (G) =>
        (for all V of Adjacencies.Get (G.Adj, U) => V < Usize (Size (G))));
   --  Return whether every adjacency entry names a vertex.
   --  @param G Vertex identifiers start at zero; adjacency storage starts at
   --  one.
   --  @return True when every stored target names a graph vertex.
   function Has_Edge (G : Graph; U, V : Usize) return Boolean is
     (U < Usize (Size (G)) and then
        (for some W of Adjacencies.Get (G.Adj, Index'Base (U) + 1) => W = V));
   --  Return whether an outgoing edge connects U to V.
   --  @param G Vertex identifiers start at zero; adjacency storage starts at
   --  one.
   --  @param U Zero-based source vertex of the edge.
   --  @param V Zero-based destination vertex.
   --  @return True when the requested outgoing edge exists.
   function Is_Valid_Coloring (G : Graph; Colors : Colorings.Sequence)
     return Boolean is
     (Colorings.Length (Colors) = Counts.To_Big_Integer (Size (G)) and then
        (for all U in 1 .. Size (G) =>
           (for all V in 1 .. Size (G) =>
              (if Has_Edge (G, Usize (U - 1), Usize (V - 1)) then
                 Colorings.Get (Colors, Counts.To_Big_Integer (U))
                   /= Colorings.Get (Colors, Counts.To_Big_Integer (V))))))
     with Pre => Well_Formed (G);
   --  Return whether every directed edge has differently colored endpoints.
   --  @param G Vertex identifiers start at zero; adjacency storage starts at
   --  one.
   --  @param Colors Boolean vertex colors in vertex-index order.
   --  @return True when the color count matches Size and every edge changes
   --  color.
   --  </preamble>

   --  <helpers>
   --  </helpers>
   --  <proofs>
   --  </proofs>

   --  <spec>
   function Check_Bipartite (G : Graph) return Optional_Coloring
     with Pre => Well_Formed (G),
       Post => (if Check_Bipartite'Result.Present then
                  Is_Valid_Coloring (G, Check_Bipartite'Result.Colors));
   --  Return a valid coloring when one exists; otherwise return None.
   --  @param G Vertex identifiers start at zero; adjacency storage starts at
   --  one.
   --  @return A valid coloring, or an absent coloring when none exists.

   procedure Lemma_No_Coloring (G : Graph; Colors : Colorings.Sequence)
     with Ghost, Always_Terminates,
       Pre => Well_Formed (G),
       Post => (if not Check_Bipartite (G).Present then
                  not Is_Valid_Coloring (G, Colors));
   --  Prove that rejection excludes every candidate coloring.
   --  @param G Vertex identifiers start at zero; adjacency storage starts at
   --  one.
   --  @param Colors Boolean vertex colors in vertex-index order.
   --  </spec>
end Bipartite_Check;
package body Bipartite_Check with SPARK_Mode is
   --  <code>
   function Check_Bipartite (G : Graph) return Optional_Coloring is
   begin
      raise Program_Error;
      return (Present => False);
   end Check_Bipartite;

   procedure Lemma_No_Coloring (G : Graph; Colors : Colorings.Sequence) is
   begin
      raise Program_Error;
   end Lemma_No_Coloring;
   --  </code>
end Bipartite_Check;
