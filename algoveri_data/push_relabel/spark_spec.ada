with Interfaces;
with SPARK.Big_Integers; use SPARK.Big_Integers;
with SPARK.Containers.Formal.Unbounded_Vectors;
with SPARK.Containers.Functional.Maps;

package Push_Relabel with SPARK_Mode is
   --  Maximum flow value in a simple directed graph with edge capacities.

   --  <preamble>
   subtype Usize is Interfaces.Unsigned_64;
   --  The full 64-bit machine vertex-index range.
   subtype I64 is Interfaces.Integer_64;
   --  Signed 64-bit capacities and the returned flow value.
   use type Usize;
   package Vertex_Numbers is new Unsigned_Conversions (Usize);
   --  Mathematical interpretation of machine vertex indices.
   package Amounts is new Signed_Conversions (I64);
   --  Mathematical interpretation of signed machine integers.
   type Edge is record
      Target : Usize;
      --  Zero-based destination vertex.
      Capacity : I64;
      --  Signed edge capacity.
   end record;
   --  An outgoing edge with its capacity.
   package Edges is new SPARK.Containers.Formal.Unbounded_Vectors
     (Index_Type => Positive, Element_Type => Edge);
   --  Outgoing edges of a vertex, in arbitrary order.
   package Adjacencies is new SPARK.Containers.Formal.Unbounded_Vectors
     (Index_Type => Positive, Element_Type => Edges.Vector, "=" => Edges."=");
   --  One-based adjacency storage for zero-based graph vertices.
   type Capacity_Graph is record
      Adj : Adjacencies.Vector;
      --  Outgoing adjacency vectors.
   end record;
   --  A graph whose vertex count is the adjacency vector length.
   type Edge_Key is record
      U : Big_Integer;
      --  Tail of the pair.
      V : Big_Integer;
      --  Head of the pair.
   end record;
   --  A pair of mathematical integers: the key (u, v) of a flow map.
   package Flow_Maps is new SPARK.Containers.Functional.Maps
     (Key_Type => Edge_Key, Element_Type => Big_Integer);
   --  Finite maps from pairs of integers to integers.
   subtype Flow_Map is Flow_Maps.Map;
   --  A finite assignment of mathematical flow amounts to vertex pairs.
   function Size (Graph : Capacity_Graph) return Natural is
     (Adjacencies.Last_Index (Graph.Adj));
   --  Return the number of vertices.
   --  @param Graph Vertex identifiers start at zero; adjacency storage starts
   --  at one.
   --  @return Adjacency storage length; isolated vertices have their own rows.
   function Out_Degree (Graph : Capacity_Graph; U : Positive) return Natural is
     (Edges.Last_Index (Adjacencies.Element (Graph.Adj, U)))
     with Pre => U <= Size (Graph);
   --  Return the number of edges stored for the vertex at storage index U.
   --  @param Graph Vertex identifiers start at zero; adjacency storage starts
   --  at one.
   --  @param U One-based adjacency storage row.
   --  @return Number of edges in storage row U.
   function Edge_At (Graph : Capacity_Graph; U, I : Positive) return Edge is
     (Edges.Element (Adjacencies.Element (Graph.Adj, U), I))
     with Pre => U <= Size (Graph) and then I <= Out_Degree (Graph, U);
   --  Return the I-th edge stored for the vertex at storage index U.
   --  @param Graph Vertex identifiers start at zero; adjacency storage starts
   --  at one.
   --  @param U One-based adjacency storage row.
   --  @param I One-based position within the selected edge row.
   --  @return Edge entry at one-based position I in storage row U.
   function Well_Formed (Graph : Capacity_Graph) return Boolean is
     ((for all U in 1 .. Size (Graph) =>
         (for all I in 1 .. Out_Degree (Graph, U) =>
            Edge_At (Graph, U, I).Target < Usize (Size (Graph))))
      and then
        (for all U in 1 .. Size (Graph) =>
           (for all I in 1 .. Out_Degree (Graph, U) =>
              (for all J in 1 .. Out_Degree (Graph, U) =>
                 (if I /= J then
                    Edge_At (Graph, U, I).Target /= Edge_At (Graph, U,
                      J).Target)))));
   --  Return whether every target is a vertex and no vertex has two edges
   --  to the same target.
   --  @param Graph Vertex identifiers start at zero; adjacency storage starts
   --  at one.
   --  @return True when targets are in range and each row has distinct
   --  targets.
   function Fits_Capacity
     (Graph : Capacity_Graph; U, V, Amount : Big_Integer) return Boolean is
     (0 <= U and then U < To_Big_Integer (Size (Graph))
      and then
        (for some I in 1 .. Out_Degree (Graph, To_Integer (U) + 1) =>
           Vertex_Numbers.To_Big_Integer
             (Edge_At (Graph, To_Integer (U) + 1, I).Target) = V
           and then Amount <= Amounts.To_Big_Integer
             (Edge_At (Graph, To_Integer (U) + 1, I).Capacity)))
     with Ghost;
   --  Return whether U has an edge to V whose capacity is at least Amount.
   --  @param Graph Vertex identifiers start at zero; adjacency storage starts
   --  at one.
   --  @param U Candidate mathematical source identifier; negative or
   --  out-of-range values give False.
   --  @param V Candidate mathematical target identifier to match against
   --  stored edges.
   --  @param Amount Signed threshold to compare with the edge capacity.
   --  @return True when U has an edge to V with capacity at least Amount.
   function Get_Flow (F : Flow_Map; U, V : Big_Integer) return Big_Integer is
     (if Flow_Maps.Has_Key (F, (U, V)) then Flow_Maps.Get (F, (U, V)) else 0)
     with Ghost;
   --  Return the flow F assigns to (U, V), zero where F has no entry.
   --  @param F Finite flow assignment; missing entries contribute zero.
   --  @param U Mathematical source key; arbitrary integers are permitted.
   --  @param V Mathematical destination key; arbitrary integers are permitted.
   --  @return Assigned flow at (U, V), or zero for a missing map entry.
   function Respects_Capacity
     (Graph : Capacity_Graph; F : Flow_Map) return Boolean is
     (for all K of F =>
        (if Flow_Maps.Get (F, K) > 0 then
           Fits_Capacity (Graph, K.U, K.V, Flow_Maps.Get (F, K))))
     with Ghost => SPARKlib_Full;
   --  Return whether every positive entry of F lies on an edge and is at
   --  most its capacity.
   --  @param Graph Vertex identifiers start at zero; adjacency storage starts
   --  at one.
   --  @param F Finite flow assignment; missing entries contribute zero.
   --  @return True when every positive assigned flow is on an edge within
   --  capacity.
   function Sum_Flow_Out
     (Graph : Capacity_Graph; F : Flow_Map; U, Idx : Natural)
      return Big_Integer is
     (if Idx = 0 then 0
      else Sum_Flow_Out (Graph, F, U, Idx - 1)
        + Get_Flow
            (F, To_Big_Integer (U),
             Vertex_Numbers.To_Big_Integer (Edge_At (Graph, U + 1,
               Idx).Target)))
     with Ghost,
       Pre => U < Size (Graph) and then Idx <= Out_Degree (Graph, U + 1),
       Subprogram_Variant => (Decreases => Idx);
   --  Return the flow F sends from vertex U along its first Idx edges.
   --  @param Graph Vertex identifiers start at zero; adjacency storage starts
   --  at one.
   --  @param F Finite flow assignment; missing entries contribute zero.
   --  @param U Zero-based source vertex of the edge.
   --  @param Idx Number of outgoing edges included in the sum.
   --  @return Total assigned flow on the first Idx edges leaving U.
   function Sum_Flow_In
     (F : Flow_Map; U, V_Idx : Natural) return Big_Integer is
     (if V_Idx = 0 then 0
      else Sum_Flow_In (F, U, V_Idx - 1)
        + Get_Flow (F, To_Big_Integer (V_Idx - 1), To_Big_Integer (U)))
     with Ghost, Subprogram_Variant => (Decreases => V_Idx);
   --  Return the flow F sends into vertex U from the vertices below V_Idx.
   --  @param F Finite flow assignment; missing entries contribute zero.
   --  @param U Nonnegative destination key at which incoming flow is summed.
   --  @param V_Idx Exclusive upper bound on incoming source vertex indices.
   --  @return Total assigned flow into U from vertices below V_Idx.
   function Total_Flow_Out
     (Graph : Capacity_Graph; F : Flow_Map; U : Natural) return Big_Integer is
     (Sum_Flow_Out (Graph, F, U, Out_Degree (Graph, U + 1)))
     with Ghost, Pre => U < Size (Graph);
   --  Return the flow F sends out of vertex U along its edges.
   --  @param Graph Vertex identifiers start at zero; adjacency storage starts
   --  at one.
   --  @param F Finite flow assignment; missing entries contribute zero.
   --  @param U Zero-based source vertex of the edge.
   --  @return Sum of assigned flow on the outgoing edges of U.
   function Total_Flow_In
     (Graph : Capacity_Graph; F : Flow_Map; U : Natural) return Big_Integer is
     (Sum_Flow_In (F, U, Size (Graph)))
     with Ghost;
   --  Return the flow F sends into vertex U from every vertex.
   --  @param Graph Vertex identifiers start at zero; adjacency storage starts
   --  at one.
   --  @param F Finite flow assignment; missing entries contribute zero.
   --  @param U Nonnegative destination key at which incoming flow is summed.
   --  @return Sum of assigned flow into U from all graph vertices.
   function Is_Conserved
     (Graph : Capacity_Graph; F : Flow_Map; S, T : Natural) return Boolean is
     (for all U in 0 .. Size (Graph) - 1 =>
        (if U /= S and then U /= T then
           Total_Flow_In (Graph, F, U) = Total_Flow_Out (Graph, F, U)))
     with Ghost;
   --  Return whether flow in equals flow out at every vertex but S and T.
   --  @param Graph Vertex identifiers start at zero; adjacency storage starts
   --  at one.
   --  @param F Finite flow assignment; missing entries contribute zero.
   --  @param S Source index exempted from conservation; an out-of-range index
   --  exempts no vertex.
   --  @param T Sink index exempted from conservation; an out-of-range index
   --  exempts no vertex.
   --  @return True when flow balances at every vertex other than S and T.
   function Is_Valid_Flow
     (Graph : Capacity_Graph; F : Flow_Map; S, T : Natural) return Boolean is
     (Respects_Capacity (Graph, F)
      and then Is_Conserved (Graph, F, S, T)
      and then (for all K of F => Flow_Maps.Get (F, K) >= 0))
     with Ghost => SPARKlib_Full;
   --  Return whether F is a flow from S to T: within capacity, conserved
   --  and nonnegative.
   --  @param Graph Vertex identifiers start at zero; adjacency storage starts
   --  at one.
   --  @param F Finite flow assignment; missing entries contribute zero.
   --  @param S Source index exempted from conservation; an out-of-range index
   --  exempts no vertex.
   --  @param T Sink index exempted from conservation; an out-of-range index
   --  exempts no vertex.
   --  @return True for a nonnegative capacity-respecting flow conserved
   --  outside S and T.
   function Flow_Val
     (Graph : Capacity_Graph; F : Flow_Map; S : Natural) return Big_Integer is
     (Total_Flow_Out (Graph, F, S) - Total_Flow_In (Graph, F, S))
     with Ghost, Pre => S < Size (Graph);
   --  Return the net flow F sends out of S.
   --  @param Graph Vertex identifiers start at zero; adjacency storage starts
   --  at one.
   --  @param F Finite flow assignment; missing entries contribute zero.
   --  @param S Zero-based source vertex of the flow.
   --  @return Outgoing flow minus incoming flow at S.
   function Capacities_Bounded (Graph : Capacity_Graph) return Boolean is
     (Size (Graph) <= 1000
      and then
        (for all U in 1 .. Size (Graph) =>
           (for all I in 1 .. Out_Degree (Graph, U) =>
              Edge_At (Graph, U, I).Capacity in 0 .. 100_000)));
   --  Return whether the graph has at most 1,000 vertices and every edge
   --  capacity is between 0 and 100,000.
   --  @param Graph Vertex identifiers start at zero; adjacency storage starts
   --  at one.
   --  @return True for at most 1,000 vertices and capacities from 0 through
   --  100,000.
   --  </preamble>

   --  <helpers>
   --  </helpers>
   --  <proofs>
   --  </proofs>

   --  <spec>
   function Max_Flow_Value
     (Graph : Capacity_Graph; S, T : Usize) return I64
     with Pre => Well_Formed (Graph)
         and then Capacities_Bounded (Graph)
         and then S < Usize (Size (Graph))
         and then T < Usize (Size (Graph))
         and then S /= T;
   --  Return the value of a maximum flow from S to T. Witness_Flow and
   --  Lemma_No_Larger_Flow state that property of the result.
   --  @param Graph Vertex identifiers start at zero; adjacency storage starts
   --  at one.
   --  @param S Zero-based source vertex of the flow.
   --  @param T Zero-based sink vertex of the flow.
   --  @return Greatest attainable net flow from S to T.

   function Witness_Flow
     (Graph : Capacity_Graph; S, T : Usize) return Flow_Map
     with Ghost => SPARKlib_Full,
       Pre => Well_Formed (Graph)
         and then Capacities_Bounded (Graph)
         and then S < Usize (Size (Graph))
         and then T < Usize (Size (Graph))
         and then S /= T,
       Post => Is_Valid_Flow
           (Graph, Witness_Flow'Result, Natural (S), Natural (T))
         and then Flow_Val (Graph, Witness_Flow'Result, Natural (S))
           = Amounts.To_Big_Integer (Max_Flow_Value (Graph, S, T));
   --  Return a valid flow from S to T whose value is the reported value:
   --  the reported value is attained.
   --  @param Graph Vertex identifiers start at zero; adjacency storage starts
   --  at one.
   --  @param S Zero-based source vertex of the flow.
   --  @param T Zero-based sink vertex of the flow.
   --  @return A feasible flow whose value equals Max_Flow_Value.

   procedure Lemma_No_Larger_Flow
     (Graph : Capacity_Graph; S, T : Usize; Other : Flow_Map)
     with Ghost => SPARKlib_Full,
       Always_Terminates,
       Pre => Well_Formed (Graph)
         and then Capacities_Bounded (Graph)
         and then S < Usize (Size (Graph))
         and then T < Usize (Size (Graph))
         and then S /= T
         and then Is_Valid_Flow (Graph, Other, Natural (S), Natural (T)),
       Post => Flow_Val (Graph, Other, Natural (S))
         <= Amounts.To_Big_Integer (Max_Flow_Value (Graph, S, T));
   --  Prove that any valid flow from S to T has at most the reported value:
   --  no flow is larger.
   --  @param Graph Vertex identifiers start at zero; adjacency storage starts
   --  at one.
   --  @param S Zero-based source vertex of the flow.
   --  @param T Zero-based sink vertex of the flow.
   --  @param Other Arbitrary feasible flow to compare with the reported
   --  maximum.
   --  </spec>
end Push_Relabel;

package body Push_Relabel with SPARK_Mode is
   --  <code>
   function Max_Flow_Value
     (Graph : Capacity_Graph; S, T : Usize) return I64 is
   begin
      raise Program_Error;
      return 0;
   end Max_Flow_Value;

   function Witness_Flow
     (Graph : Capacity_Graph; S, T : Usize) return Flow_Map is
   begin
      raise Program_Error;
      return Flow_Maps.Empty_Map;
   end Witness_Flow;

   procedure Lemma_No_Larger_Flow
     (Graph : Capacity_Graph; S, T : Usize; Other : Flow_Map) is
   begin
      raise Program_Error;
   end Lemma_No_Larger_Flow;
   --  </code>
end Push_Relabel;
