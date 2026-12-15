with Interfaces;
with SPARK.Big_Integers; use SPARK.Big_Integers;
with SPARK.Containers.Functional.Infinite_Sequences;

package K_Smallest with SPARK_Mode is
   --  Quick selection with a permutation of the original data.

   --  <preamble>
   subtype I32 is Interfaces.Integer_32;
   --  Signed 32-bit elements.
   subtype Usize is Interfaces.Unsigned_64;
   --  Unsigned 64-bit selection indices.
   use type I32;
   package Sizes is new Unsigned_Conversions (Usize);
   --  Mathematical interpretation of machine indices.
   package Values is new SPARK.Containers.Functional.Infinite_Sequences
     (Element_Type => I32, Use_Logical_Equality => True);
   --  One-based SPARKlib sequences of machine elements.
   package Indices is new SPARK.Containers.Functional.Infinite_Sequences
     (Element_Type => Big_Integer, Use_Logical_Equality => True);
   --  Mathematical index sequences for permutation certificates.
   type Selection_Result is record
      Data : Values.Sequence;
      --  Rearranged input sequence.
      Value : I32;
      --  Selected element.
   end record;
   --  Functional result of the mutable Verus operation.
   function Is_Sorted (S : Values.Sequence) return Boolean is
     (for all I in S =>
        (for all J in S =>
           (if I < J then Values.Get (S, I) <= Values.Get (S, J))))
     with Ghost;
   --  Return whether all increasing index pairs are ordered.
   --  @param S Sequence indexed from one; ordering compares its stored values.
   --  @return True for nondecreasing values, including an empty sequence.
   function Is_Valid_Index_Permutation
     (P : Indices.Sequence; N : Big_Natural) return Boolean is
     (Indices.Length (P) = N
      and then (for all I in P =>
                  Indices.Get (P, I) >= 0 and then Indices.Get (P, I) < N)
      and then (for all I in P =>
        (for all J in P =>
           (if I < J then Indices.Get (P, I) /= Indices.Get (P, J)))))
     with Ghost;
   --  Return whether P lists distinct zero-based indices of a sequence of
   --  length N.
   --  @param P Zero-based source positions, stored at one-based sequence
   --  positions.
   --  @param N Exclusive upper bound on the source positions in P.
   --  @return True when P contains each source position from zero through N -
   --  1 exactly once.
   function Is_Permutation
     (V1, V2 : Values.Sequence; P : Indices.Sequence) return Boolean is
     (Is_Valid_Index_Permutation (P, Values.Length (V1))
      and then Values.Length (V1) = Values.Length (V2)
      and then (for all I in V2 =>
        Values.Get (V2, I) = Values.Get (V1, Indices.Get (P, I) + 1)))
     with Ghost;
   --  Return whether P certifies that V2 is a permutation of V1.
   --  @param V1 Original input sequence indexed from one.
   --  @param V2 Candidate output sequence; unequal input lengths give False.
   --  @param P Zero-based source positions, stored at one-based sequence
   --  positions.
   --  @return True when P maps each element of V2 to its equal element in V1.
   function Is_Kth_Smallest
     (V : Values.Sequence; K : Usize; Val : I32;
      Sorted : Values.Sequence; P : Indices.Sequence) return Boolean is
     (Is_Permutation (V, Sorted, P)
      and then Is_Sorted (Sorted)
      and then Sizes.To_Big_Integer (K) < Values.Length (V)
      and then Values.Get (Sorted, Sizes.To_Big_Integer (K) + 1) = Val)
     with Ghost;
   --  Return whether Sorted and P certify the zero-based kth value.
   --  @param V Input sequence indexed from one; K uses zero-based rank.
   --  @param K Candidate zero-based rank; out-of-range ranks give False.
   --  @param Val Proposed value at rank K in nondecreasing order.
   --  @param Sorted Candidate sequence whose order and permutation
   --  relationship are tested.
   --  @param P Zero-based source positions, stored at one-based sequence
   --  positions.
   --  @return True when Sorted and P certify Val at one-based position K + 1.
   --  </preamble>

   --  <helpers>
   --  </helpers>
   --  <proofs>
   --  </proofs>

   --  <spec>
   function Quick_Select
     (V : Values.Sequence; K : Usize) return Selection_Result
     with Pre => Sizes.To_Big_Integer (K) < Values.Length (V),
       Post => Values.Length (Quick_Select'Result.Data) = Values.Length (V);
   --  Rearrange V and return its zero-based kth smallest element.
   --  @param V Input sequence indexed from one; K uses zero-based rank.
   --  @param K Zero-based rank; duplicates occupy separate ranks.
   --  @return Rearranged Data of unchanged length and Value at zero-based rank
   --  K.

   function Witness_Output_Permutation
     (V : Values.Sequence; K : Usize) return Indices.Sequence
     with Ghost,
       Pre => Sizes.To_Big_Integer (K) < Values.Length (V),
       Post => Is_Permutation
         (V, Quick_Select (V, K).Data, Witness_Output_Permutation'Result);
   --  Return the index permutation certifying preservation of the input.
   --  @param V Input sequence indexed from one; K uses zero-based rank.
   --  @param K Zero-based rank; duplicates occupy separate ranks.
   --  @return Zero-based source positions certifying Quick_Select.Data.

   function Witness_Sorted
     (V : Values.Sequence; K : Usize) return Values.Sequence
     with Ghost,
       Pre => Sizes.To_Big_Integer (K) < Values.Length (V),
       Post => Values.Length (Witness_Sorted'Result) = Values.Length (V)
         and then Is_Sorted (Witness_Sorted'Result)
         and then Values.Get
           (Witness_Sorted'Result, Sizes.To_Big_Integer (K) + 1)
           = Quick_Select (V, K).Value;
   --  Return a sorted sequence attaining the selected value at index K.
   --  @param V Input sequence indexed from one; K uses zero-based rank.
   --  @param K Zero-based rank; duplicates occupy separate ranks.
   --  @return A nondecreasing sequence with the selected Value at position K +
   --  1.

   function Witness_Sorted_Permutation
     (V : Values.Sequence; K : Usize) return Indices.Sequence
     with Ghost,
       Pre => Sizes.To_Big_Integer (K) < Values.Length (V),
       Post => Is_Permutation
         (V, Witness_Sorted (V, K), Witness_Sorted_Permutation'Result);
   --  Return the index permutation certifying the sorted witness.
   --  @param V Input sequence indexed from one; K uses zero-based rank.
   --  @param K Zero-based rank; duplicates occupy separate ranks.
   --  @return Zero-based source positions certifying Witness_Sorted.
   --  </spec>
end K_Smallest;

package body K_Smallest with SPARK_Mode is
   --  <code>
   function Quick_Select
     (V : Values.Sequence; K : Usize) return Selection_Result is
   begin
      raise Program_Error;
      return (V, 0);
   end Quick_Select;

   function Witness_Output_Permutation
     (V : Values.Sequence; K : Usize) return Indices.Sequence is
   begin
      raise Program_Error;
      return Indices.Empty_Sequence;
   end Witness_Output_Permutation;

   function Witness_Sorted
     (V : Values.Sequence; K : Usize) return Values.Sequence is
   begin
      raise Program_Error;
      return Values.Empty_Sequence;
   end Witness_Sorted;

   function Witness_Sorted_Permutation
     (V : Values.Sequence; K : Usize) return Indices.Sequence is
   begin
      raise Program_Error;
      return Indices.Empty_Sequence;
   end Witness_Sorted_Permutation;
   --  </code>
end K_Smallest;
