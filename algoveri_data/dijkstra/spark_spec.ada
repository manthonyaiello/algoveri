with Interfaces;
with SPARK.Big_Integers; use SPARK.Big_Integers;
with SPARK.Containers.Formal.Unbounded_Vectors;

package Dijkstra with SPARK_Mode is
   --  Shortest distances in a simple directed graph with nonnegative weights.

   --  Candidate acceptance requires a complete termination proof with
   --  Always_Terminates => True set on the entry in an analysis copy.
   --  Every termination check must be proved.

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
   --  Some(distance) or None, preserving the Verus option distinction.
   package Distances is new SPARK.Containers.Formal.Unbounded_Vectors
     (Index_Type => Positive, Element_Type => Optional_Distance);
   --  One optional distance for each graph vertex.
   function Size (Graph : Weighted_Graph) return Natural is
     (Adjacencies.Last_Index (Graph.Adj));
   --  Return the number of vertices.
   function Well_Formed (Graph : Weighted_Graph) return Boolean is
     (Size (Graph) <= 100_000
      and then
        (for all U in 1 .. Size (Graph) =>
           (for all I in 1 .. Edges.Last_Index (Adjacencies.Element (Graph.Adj, U)) =>
              Edges.Element (Adjacencies.Element (Graph.Adj, U), I).Target < Usize (Size (Graph))
              and then Edges.Element (Adjacencies.Element (Graph.Adj, U), I).Weight in 0 .. 100_000
              and then
                (for all J in 1 .. Edges.Last_Index (Adjacencies.Element (Graph.Adj, U)) =>
                   (if I /= J then
                      Edges.Element (Adjacencies.Element (Graph.Adj, U), I).Target
                      /= Edges.Element (Adjacencies.Element (Graph.Adj, U), J).Target)))));
   --  Return the combined Verus well-formedness, weight, and size conditions.
   function Tight_Edge
     (Graph : Weighted_Graph; Res : Distances.Vector; U, V : Positive) return Boolean is
     (Distances.Element (Res, U).Present
      and then Distances.Element (Res, V).Present
      and then
        (for some I in 1 .. Edges.Last_Index (Adjacencies.Element (Graph.Adj, U)) =>
           Edges.Element (Adjacencies.Element (Graph.Adj, U), I).Target = Usize (V - 1)
           and then Integers.To_Big_Integer (Distances.Element (Res, V).Distance)
             = Integers.To_Big_Integer (Distances.Element (Res, U).Distance)
               + Integers.To_Big_Integer
                   (Edges.Element (Adjacencies.Element (Graph.Adj, U), I).Weight)))
     with Ghost,
       Pre => Well_Formed (Graph) and then Distances.Last_Index (Res) = Size (Graph)
         and then U <= Size (Graph) and then V <= Size (Graph);
   --  Return whether an edge realizes equality between finite endpoint distances.
   function Tight_Path
     (Graph : Weighted_Graph; Res : Distances.Vector; Start, V : Positive;
      Steps : Natural) return Boolean is
     (if V = Start then
         Distances.Element (Res, V).Present
         and then Distances.Element (Res, V).Distance = 0
      elsif Steps = 0 then False
      else (for some U in 1 .. Size (Graph) =>
              Tight_Edge (Graph, Res, U, V)
              and then Tight_Path (Graph, Res, Start, U, Steps - 1)))
     with Ghost,
       Pre => Well_Formed (Graph) and then Distances.Last_Index (Res) = Size (Graph)
         and then Start <= Size (Graph) and then V <= Size (Graph),
       Subprogram_Variant => (Decreases => Steps);
   --  Return whether a tight path of at most Steps edges reaches V from Start.
   --  </preamble>

   --  <helpers>
   --  </helpers>
   --  <proofs>
   --  </proofs>

   --  <spec>
   procedure Shortest_Paths
     (Graph : Weighted_Graph; Start : Usize; Res : out Distances.Vector)
     with Always_Terminates => False,
       Pre => Well_Formed (Graph) and then Start < Usize (Size (Graph)),
       Post => Distances.Last_Index (Res) = Size (Graph)
         and then Distances.Element (Res, Natural (Start) + 1).Present
         and then Distances.Element (Res, Natural (Start) + 1).Distance = 0
         and then
           (for all V in 1 .. Size (Graph) =>
              (if Distances.Element (Res, V).Present then
                 Tight_Path (Graph, Res, Natural (Start) + 1, V, Size (Graph) - 1)))
         and then
           (for all U in 1 .. Size (Graph) =>
              (if Distances.Element (Res, U).Present then
                 (for all I in 1 .. Edges.Last_Index (Adjacencies.Element (Graph.Adj, U)) =>
                    Distances.Element
                      (Res, Natural (Edges.Element (Adjacencies.Element (Graph.Adj, U), I).Target) + 1).Present
                    and then
                      Integers.To_Big_Integer
                        (Distances.Element
                          (Res, Natural (Edges.Element (Adjacencies.Element (Graph.Adj, U), I).Target) + 1).Distance)
                      <= Integers.To_Big_Integer (Distances.Element (Res, U).Distance)
                        + Integers.To_Big_Integer
                            (Edges.Element (Adjacencies.Element (Graph.Adj, U), I).Weight))));
   --  Return attainable shortest distances, with None exactly for unreachable vertices.
   --  </spec>
end Dijkstra;

package body Dijkstra with SPARK_Mode is
   --  <code>
   procedure Shortest_Paths
     (Graph : Weighted_Graph; Start : Usize; Res : out Distances.Vector) is
   begin
      raise Program_Error;
   end Shortest_Paths;
   --  </code>
end Dijkstra;
