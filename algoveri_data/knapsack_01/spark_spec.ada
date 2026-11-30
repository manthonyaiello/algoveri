with Interfaces;
with SPARK.Containers.Formal.Unbounded_Vectors;

package Knapsack_01 with SPARK_Mode is
   --  The 0/1 knapsack optimum over machine-sized weights and values.

   --  <preamble>
   subtype U64 is Interfaces.Unsigned_64;
   --  The full Verus u64 range.
   use type U64;
   package Vectors is new SPARK.Containers.Formal.Unbounded_Vectors
     (Index_Type => Positive, Element_Type => U64);
   --  One-based SPARKlib vectors of weights and values.
   function Bounded (Items : Vectors.Vector) return Boolean is
     (Vectors.Last_Index (Items) <= 100
      and then (for all I in 1 .. Vectors.Last_Index (Items) =>
                  Vectors.Element (Items, I) <= 1000));
   --  Return whether Items satisfies the pilot's item bounds.
   function Optimum
     (Weights, Values : Vectors.Vector; N : Natural; Capacity : U64) return U64
     is
       (if N = 0 then 0
        elsif Vectors.Element (Weights, N) > Capacity then
           Optimum (Weights, Values, N - 1, Capacity)
        else U64'Max
          (Optimum (Weights, Values, N - 1, Capacity),
           Vectors.Element (Values, N)
           + Optimum (Weights, Values, N - 1,
                      Capacity - Vectors.Element (Weights, N))))
     with Ghost,
       Pre => Bounded (Weights) and then Bounded (Values)
         and then Vectors.Last_Index (Weights) = Vectors.Last_Index (Values)
         and then N <= Vectors.Last_Index (Weights) and then Capacity <= 1000,
       Post => Optimum'Result <= U64 (1000 * N),
       Subprogram_Variant => (Decreases => N);
   --  Maximum over all feasible selections of the first N items.
   --  The two branches partition Boolean selections by their final element.
   --  </preamble>

   --  <helpers>
   --  </helpers>
   --  <proofs>
   --  </proofs>

   --  <spec>
   procedure Solve
     (Weights, Values : Vectors.Vector; Capacity : U64; Result : out U64)
     with Always_Terminates => False,
       Pre => Bounded (Weights) and then Bounded (Values)
         and then Vectors.Last_Index (Weights) = Vectors.Last_Index (Values)
         and then Capacity <= 1000,
       Post => Result = Optimum
         (Weights, Values, Vectors.Last_Index (Weights), Capacity);
   --  Return the attainable upper bound on values of all feasible selections.
   --  </spec>
end Knapsack_01;

package body Knapsack_01 with SPARK_Mode is
   --  <code>
   procedure Solve
     (Weights, Values : Vectors.Vector; Capacity : U64; Result : out U64) is
   begin
      raise Program_Error;
   end Solve;
   --  </code>
end Knapsack_01;
