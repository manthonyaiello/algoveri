with Interfaces;
with SPARK.Containers.Formal.Unbounded_Vectors;
with SPARK.Containers.Functional.Infinite_Sequences;
with SPARK.Big_Integers; use SPARK.Big_Integers;

package Knapsack_01 with SPARK_Mode is
   --  The attainable maximum over all feasible Boolean selections.

   --  <preamble>
   subtype U64 is Interfaces.Unsigned_64;
   --  The full Verus u64 range.
   use type U64;
   package Vectors is new SPARK.Containers.Formal.Unbounded_Vectors
     (Index_Type => Positive, Element_Type => U64);
   --  One-based SPARKlib vectors of weights and values.
   package Value_Numbers is new Unsigned_Conversions (U64);
   --  Mathematical interpretation of machine weights and values.
   package Selections is new SPARK.Containers.Functional.Infinite_Sequences
     (Element_Type => Boolean, Use_Logical_Equality => True);
   --  Unbounded Boolean selections, indexed from one.
   function Total_Weight
     (Selected : Selections.Sequence; Weights : Vectors.Vector)
      return Big_Integer is
     (if Selections.Length (Selected) = 0 then 0
      else Total_Weight
        (Selections.Remove (Selected, Selections.Last (Selected)), Weights)
        + (if Selections.Get (Selected, Selections.Last (Selected)) then
             Value_Numbers.To_Big_Integer
               (Vectors.Element (Weights, To_Integer (Selections.Length
                 (Selected))))
           else 0))
     with Ghost,
       Pre => Selections.Length (Selected) <= To_Big_Integer
         (Vectors.Last_Index (Weights)),
       Subprogram_Variant => (Decreases => Selections.Length (Selected));
   --  Sum the weights of the selected items using mathematical integers.
   --  @param Selected Boolean item choices; True selects the item at the same
   --  one-based index.
   --  @param Weights Item weights indexed from one; zero weights are
   --  permitted.
   --  @return Sum of weights at selected positions; unselected items
   --  contribute zero.
   function Total_Value
     (Selected : Selections.Sequence; Values : Vectors.Vector)
      return Big_Integer is
     (if Selections.Length (Selected) = 0 then 0
      else Total_Value
        (Selections.Remove (Selected, Selections.Last (Selected)), Values)
        + (if Selections.Get (Selected, Selections.Last (Selected)) then
             Value_Numbers.To_Big_Integer
               (Vectors.Element (Values, To_Integer (Selections.Length
                 (Selected))))
           else 0))
     with Ghost,
       Pre => Selections.Length (Selected) <= To_Big_Integer
         (Vectors.Last_Index (Values)),
       Subprogram_Variant => (Decreases => Selections.Length (Selected));
   --  Sum the values of the selected items using mathematical integers.
   --  @param Selected Boolean item choices; True selects the item at the same
   --  one-based index.
   --  @param Values Item values paired with Selected at the same one-based
   --  index.
   --  @return Sum of values at selected positions; unselected items contribute
   --  zero.
   function Is_Valid_Strategy
     (Selected : Selections.Sequence; Weights : Vectors.Vector; Capacity : U64)
      return Boolean is
     (Selections.Length (Selected) = To_Big_Integer (Vectors.Last_Index
       (Weights))
      and then Total_Weight (Selected, Weights) <=
        Value_Numbers.To_Big_Integer (Capacity))
     with Ghost;
   --  Return whether one choice per item respects the capacity.
   --  @param Selected Boolean item choices; True selects the item at the same
   --  one-based index.
   --  @param Weights Item weights indexed from one; zero weights are
   --  permitted.
   --  @param Capacity Inclusive bound on the mathematical sum of selected item
   --  weights.
   --  @return True for one Boolean choice per item with total weight at most
   --  Capacity.
   --  </preamble>

   --  <helpers>
   --  </helpers>
   --  <proofs>
   --  </proofs>

   --  <spec>
   function Solve
     (Weights, Values : Vectors.Vector; Capacity : U64) return U64
     with Pre => Vectors.Last_Index (Weights) = Vectors.Last_Index (Values)
       and then Vectors.Last_Index (Weights) <= 100
       and then Capacity <= 1000
       and then (for all I in 1 .. Vectors.Last_Index (Weights) =>
                   Vectors.Element (Weights, I) <= 1000)
       and then (for all I in 1 .. Vectors.Last_Index (Values) =>
                   Vectors.Element (Values, I) <= 1000);
   --  Return the maximum attainable value, characterized by the ghost entries.
   --  @param Weights Item weights indexed from one; zero weights are
   --  permitted.
   --  @param Values Item values paired with Weights at the same one-based
   --  index.
   --  @param Capacity Inclusive bound on the mathematical sum of selected item
   --  weights.
   --  @return Greatest total value attained by a feasible Boolean item
   --  selection.

   function Witness_Selection
     (Weights, Values : Vectors.Vector; Capacity : U64) return
       Selections.Sequence
     with Ghost,
       Pre => Vectors.Last_Index (Weights) = Vectors.Last_Index (Values)
         and then Vectors.Last_Index (Weights) <= 100
         and then Capacity <= 1000
         and then (for all I in 1 .. Vectors.Last_Index (Weights) =>
                     Vectors.Element (Weights, I) <= 1000)
         and then (for all I in 1 .. Vectors.Last_Index (Values) =>
                     Vectors.Element (Values, I) <= 1000),
       Post => Is_Valid_Strategy (Witness_Selection'Result, Weights, Capacity)
         and then Total_Value (Witness_Selection'Result, Values)
           = Value_Numbers.To_Big_Integer (Solve (Weights, Values, Capacity));
   --  Return a feasible selection attaining the reported maximum.
   --  @param Weights Item weights indexed from one; zero weights are
   --  permitted.
   --  @param Values Item values paired with Weights at the same one-based
   --  index.
   --  @param Capacity Inclusive bound on the mathematical sum of selected item
   --  weights.
   --  @return One Boolean per item selecting a feasible strategy with value
   --  Solve.

   procedure Lemma_Upper_Bound
     (Weights, Values : Vectors.Vector; Capacity : U64; Selected :
       Selections.Sequence)
     with Ghost,
       Always_Terminates,
       Pre => Vectors.Last_Index (Weights) = Vectors.Last_Index (Values)
         and then Vectors.Last_Index (Weights) <= 100
         and then Capacity <= 1000
         and then (for all I in 1 .. Vectors.Last_Index (Weights) =>
                     Vectors.Element (Weights, I) <= 1000)
         and then (for all I in 1 .. Vectors.Last_Index (Values) =>
                     Vectors.Element (Values, I) <= 1000),
       Post => (if Is_Valid_Strategy (Selected, Weights, Capacity) then
                  Total_Value (Selected, Values)
                    <= Value_Numbers.To_Big_Integer (Solve (Weights, Values,
                      Capacity)));
   --  Prove that any feasible selection is bounded by the reported maximum.
   --  @param Weights Item weights indexed from one; zero weights are
   --  permitted.
   --  @param Values Item values paired with Weights at the same one-based
   --  index.
   --  @param Capacity Inclusive bound on the mathematical sum of selected item
   --  weights.
   --  @param Selected Boolean item choices; True selects the item at the same
   --  one-based index.
   --  </spec>
end Knapsack_01;

package body Knapsack_01 with SPARK_Mode is
   --  <code>
   function Solve
     (Weights, Values : Vectors.Vector; Capacity : U64) return U64 is
   begin
      raise Program_Error;
      return 0;
   end Solve;

   function Witness_Selection
     (Weights, Values : Vectors.Vector; Capacity : U64) return
       Selections.Sequence is
   begin
      raise Program_Error;
      return Selections.Empty_Sequence;
   end Witness_Selection;

   procedure Lemma_Upper_Bound
     (Weights, Values : Vectors.Vector; Capacity : U64; Selected :
       Selections.Sequence) is
   begin
      raise Program_Error;
   end Lemma_Upper_Bound;
   --  </code>
end Knapsack_01;
