with Interfaces;
with SPARK.Big_Integers; use SPARK.Big_Integers;
with SPARK.Containers.Functional.Vectors;
with SPARK.Containers.Functional.Infinite_Sequences;

package Knapsack_Unbounded with SPARK_Mode is
   --  An attainable maximum value with unlimited copies of each item.

   --  Candidate acceptance requires a complete termination proof, with
   --  functions subject to their implicit termination obligation.
   --  Every termination check must be proved.

   --  <preamble>
   subtype U64 is Interfaces.Unsigned_64;
   --  Machine weights, values, capacity and result, matching Verus u64.
   use type U64;
   package U64_Integers is new Unsigned_Conversions (U64);
   --  Mathematical interpretation of unsigned machine integers.
   type Index is range 1 .. 2 ** 64 - 1;
   --  One-based storage positions spanning every usize vector length.
   subtype Item_Count is Index'Base range 0 .. Index'Last;
   --  Vector lengths and prefix lengths, including the empty prefix.
   package Vectors is new SPARK.Containers.Functional.Vectors
     (Index_Type => Index, Element_Type => U64, Use_Logical_Equality => True);
   --  One-based SPARKlib vectors of weights and values.
   package Int_Seqs is new SPARK.Containers.Functional.Infinite_Sequences
     (Element_Type => Big_Integer, Use_Logical_Equality => True);
   --  Unbounded sequences of mathematical integer counts and item data.
   use type Int_Seqs.Sequence;
   function Total_Weight
     (Counts, Weights : Int_Seqs.Sequence) return Big_Integer is
     (if Int_Seqs.Length (Counts) = 0 then 0
      else Int_Seqs.Get (Counts, 1) * Int_Seqs.Get (Weights, 1)
        + Total_Weight
            (Int_Seqs.Remove (Counts, 1), Int_Seqs.Remove (Weights, 1)))
     with Ghost,
       Pre => Int_Seqs.Length (Counts) = Int_Seqs.Length (Weights),
       Subprogram_Variant => (Decreases => Int_Seqs.Length (Counts));
   --  Sum each count times the weight at the same position.
   function Total_Value
     (Counts, Values : Int_Seqs.Sequence) return Big_Integer is
     (if Int_Seqs.Length (Counts) = 0 then 0
      else Int_Seqs.Get (Counts, 1) * Int_Seqs.Get (Values, 1)
        + Total_Value
            (Int_Seqs.Remove (Counts, 1), Int_Seqs.Remove (Values, 1)))
     with Ghost,
       Pre => Int_Seqs.Length (Counts) = Int_Seqs.Length (Values),
       Subprogram_Variant => (Decreases => Int_Seqs.Length (Counts));
   --  Sum each count times the value at the same position.
   function Is_Valid_Strategy
     (Counts, Weights : Int_Seqs.Sequence; Capacity : Big_Integer)
      return Boolean is
     (Int_Seqs.Length (Counts) = Int_Seqs.Length (Weights)
      and then (for all I in Counts => Int_Seqs.Get (Counts, I) >= 0)
      and then Total_Weight (Counts, Weights) <= Capacity)
     with Ghost;
   --  Test that nonnegative counts fit the supplied capacity.
   function Prefix_To_Int
     (Items : Vectors.Sequence; Last : Item_Count) return Int_Seqs.Sequence is
     (if Last = 0 then Int_Seqs.Empty_Sequence
      else Int_Seqs.Add
        (Prefix_To_Int (Items, Last - 1),
         U64_Integers.To_Big_Integer (Vectors.Get (Items, Last))))
     with Ghost,
       Pre => Last <= Vectors.Last (Items),
       Subprogram_Variant => (Decreases => Last);
   --  Convert the first Last machine entries to mathematical integers.
   function Seq_U64_To_Int (Items : Vectors.Sequence) return Int_Seqs.Sequence is
     (Prefix_To_Int (Items, Vectors.Last (Items))) with Ghost;
   --  Convert all entries to mathematical integers.
   --  </preamble>

   --  <helpers>
   --  </helpers>
   --  <proofs>
   --  </proofs>

   --  <spec>
   function Solve_Knapsack_Unbounded
     (Weights, Values : Vectors.Sequence; Capacity : U64) return U64
     with Pre => Vectors.Last (Weights) = Vectors.Last (Values)
       and then Vectors.Last (Weights) > 0
       and then Capacity <= 1000
       and then (for all I in 1 .. Vectors.Last (Weights) =>
                   Vectors.Get (Weights, I) in 1 .. 1000)
       and then (for all I in 1 .. Vectors.Last (Values) =>
                   Vectors.Get (Values, I) <= 1000);
   --  Return the maximum feasible value, attained by Witness_Counts and
   --  bounding every strategy by Lemma_Upper_Bound.

   function Witness_Counts
     (Weights, Values : Vectors.Sequence; Capacity : U64)
      return Int_Seqs.Sequence
     with Ghost,
       Pre => Vectors.Last (Weights) = Vectors.Last (Values)
       and then Vectors.Last (Weights) > 0
       and then Capacity <= 1000
       and then (for all I in 1 .. Vectors.Last (Weights) =>
                   Vectors.Get (Weights, I) in 1 .. 1000)
       and then (for all I in 1 .. Vectors.Last (Values) =>
                   Vectors.Get (Values, I) <= 1000),
       Post => Is_Valid_Strategy
         (Witness_Counts'Result, Seq_U64_To_Int (Weights),
          U64_Integers.To_Big_Integer (Capacity))
       and then Total_Value (Witness_Counts'Result, Seq_U64_To_Int (Values))
         = U64_Integers.To_Big_Integer
             (Solve_Knapsack_Unbounded (Weights, Values, Capacity));
   --  Return feasible counts attaining the reported maximum value.

   procedure Lemma_Upper_Bound
     (Weights, Values : Vectors.Sequence; Capacity : U64;
      Counts : Int_Seqs.Sequence)
     with Ghost, Always_Terminates,
       Pre => Vectors.Last (Weights) = Vectors.Last (Values)
       and then Vectors.Last (Weights) > 0
       and then Capacity <= 1000
       and then (for all I in 1 .. Vectors.Last (Weights) =>
                   Vectors.Get (Weights, I) in 1 .. 1000)
       and then (for all I in 1 .. Vectors.Last (Values) =>
                   Vectors.Get (Values, I) <= 1000)
       and then Is_Valid_Strategy
         (Counts, Seq_U64_To_Int (Weights),
          U64_Integers.To_Big_Integer (Capacity)),
       Post => Total_Value (Counts, Seq_U64_To_Int (Values))
         <= U64_Integers.To_Big_Integer
              (Solve_Knapsack_Unbounded (Weights, Values, Capacity));
   --  Prove that any feasible count sequence has value at most the result.
   --  </spec>
end Knapsack_Unbounded;

package body Knapsack_Unbounded with SPARK_Mode is
   --  <code>
   function Solve_Knapsack_Unbounded
     (Weights, Values : Vectors.Sequence; Capacity : U64) return U64 is
   begin
      raise Program_Error;
      return 0;
   end Solve_Knapsack_Unbounded;

   function Witness_Counts
     (Weights, Values : Vectors.Sequence; Capacity : U64)
      return Int_Seqs.Sequence is
   begin
      raise Program_Error;
      return Int_Seqs.Empty_Sequence;
   end Witness_Counts;

   procedure Lemma_Upper_Bound
     (Weights, Values : Vectors.Sequence; Capacity : U64;
      Counts : Int_Seqs.Sequence) is
   begin
      raise Program_Error;
   end Lemma_Upper_Bound;
   --  </code>
end Knapsack_Unbounded;
