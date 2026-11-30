with Interfaces;
with SPARK.Containers.Formal.Unbounded_Vectors;
with SPARK.Containers.Functional.Infinite_Sequences;
with SPARK.Big_Integers; use SPARK.Big_Integers;
with SPARK.Lemmas.Integer_Arithmetic;

package Knapsack_01 with SPARK_Mode is
   --  The 0/1 knapsack optimum over machine-sized weights and values.

   --  Candidate acceptance requires a complete termination proof with
   --  Always_Terminates => True set on the entry in an analysis copy.
   --  Every termination check must be proved.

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
   subtype Item_Count is Natural range 0 .. 100;
   --  The original maximum number of items.
   type Selection_Id is mod 2 ** 128;
   --  Enumeration of every Boolean selection of at most one hundred items.
   package Selection_Numbers is new Unsigned_Conversions (Selection_Id);
   --  Mathematical interpretation of selection enumeration indices.
   package Value_Numbers is new Unsigned_Conversions (U64);
   --  Mathematical interpretation of machine-sized weights and values.
   function Last_Selection (N : Item_Count) return Selection_Id is
     (if N = 0 then 0 else 2 * Last_Selection (N - 1) + 1)
     with Ghost, Subprogram_Variant => (Decreases => N);
   --  Largest encoding of an N-item Boolean selection.
   package Selections is new SPARK.Containers.Functional.Infinite_Sequences
     (Element_Type => Boolean);
   --  SPARKlib Boolean sequences representing selected items.
   function Selection (Bits : Selection_Id; N : Item_Count)
     return Selections.Sequence is
     (if N = 0 then Selections.Empty_Sequence
      else Selections.Add (Selection (Bits / 2, N - 1), Bits mod 2 = 1))
     with Ghost,
       Subprogram_Variant => (Decreases => N);
   --  Decode an enumeration index into its N-item Boolean sequence.
   function Total
     (Bits : Selection_Id; Items : Vectors.Vector; N : Item_Count) return Big_Integer is
     (if N = 0 then 0
      else Total (Bits / 2, Items, N - 1)
        + (if Selections.Get
                (Selection (Bits, N), Selections.Length (Selection (Bits, N)))
           then Value_Numbers.To_Big_Integer (Vectors.Element (Items, N)) else 0))
     with Ghost,
       Pre => N <= Vectors.Last_Index (Items),
       Subprogram_Variant => (Decreases => N);
   --  Sum the selected entries of Items in the first N positions.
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
       Post =>
         (for all Bits in Selection_Id range
            0 .. Last_Selection (Vectors.Last_Index (Weights)) =>
              (if Total (Bits, Weights, Vectors.Last_Index (Weights)) <= Value_Numbers.To_Big_Integer (Capacity)
               then Total (Bits, Values, Vectors.Last_Index (Values))
                 <= Value_Numbers.To_Big_Integer (Result)))
         and then
         (for some Bits in Selection_Id range
            0 .. Last_Selection (Vectors.Last_Index (Weights)) =>
              Total (Bits, Weights, Vectors.Last_Index (Weights)) <= Value_Numbers.To_Big_Integer (Capacity)
              and then Total (Bits, Values, Vectors.Last_Index (Values)) = Value_Numbers.To_Big_Integer (Result));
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
