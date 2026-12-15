with Interfaces;
with SPARK.Big_Integers; use SPARK.Big_Integers;
with SPARK.Containers.Formal.Unbounded_Vectors;
with SPARK.Containers.Functional.Infinite_Sequences;

package Merge_Sort with SPARK_Mode is
   --  Nondecreasing sorting with an index-permutation certificate.

   --  <preamble>
   subtype I32 is Interfaces.Integer_32;
   --  The full Verus i32 element range.
   use type I32;
   package Vectors is new SPARK.Containers.Formal.Unbounded_Vectors
     (Index_Type => Positive, Element_Type => I32);
   --  One-based storage of machine integer elements.
   package Permutations is new SPARK.Containers.Functional.Infinite_Sequences
     (Element_Type => Big_Integer, Use_Logical_Equality => True);
   --  Unbounded sequences of mathematical source indices.
   function Is_Sorted (V : Vectors.Vector) return Boolean is
     (for all I in 1 .. Vectors.Last_Index (V) =>
        (for all J in I .. Vectors.Last_Index (V) =>
           Vectors.Element (V, I) <= Vectors.Element (V, J)));
   --  Return whether the elements are nondecreasing.
   --  @param V One-based input vector; equal values occupy distinct positions.
   --  @return True for nondecreasing elements, including empty input.
   function Is_Valid_Index_Permutation
     (P : Permutations.Sequence; N : Natural) return Boolean is
     (Permutations.Length (P) = To_Big_Integer (N)
      and then
        (for all I in 1 .. N =>
           Permutations.Get (P, To_Big_Integer (I)) >= 1
           and then Permutations.Get (P, To_Big_Integer (I)) <=
             To_Big_Integer (N))
      and then
        (for all I in 1 .. N =>
           (for all J in I .. N =>
              (if I /= J then
                 Permutations.Get (P, To_Big_Integer (I))
                   /= Permutations.Get (P, To_Big_Integer (J))))))
     with Ghost;
   --  Return whether P bijectively reorders the one-based indices through N.
   --  @param P Candidate one-based source positions; bijectivity is tested by
   --  the predicate.
   --  @param N Number of positions in the permutation.
   --  @return True when P contains each position from 1 through N exactly
   --  once.
   function Is_Permutation
     (Before, After : Vectors.Vector; P : Permutations.Sequence) return
       Boolean is
     (Is_Valid_Index_Permutation (P, Vectors.Last_Index (Before))
      and then Vectors.Last_Index (Before) = Vectors.Last_Index (After)
      and then
        (for all I in 1 .. Vectors.Last_Index (Before) =>
           Vectors.Element (After, I) = Vectors.Element
             (Before, To_Integer (Permutations.Get (P, To_Big_Integer (I))))))
     with Ghost;
   --  Return whether P maps each output element to its distinct input
   --  position.
   --  @param Before Original vector to which P refers.
   --  @param After Candidate vector whose elements are related to Before by P.
   --  @param P Candidate one-based source positions; bijectivity is tested by
   --  the predicate.
   --  @return True when P bijectively relates equal-length input and output
   --  vectors.
   --  </preamble>

   --  <helpers>
   --  </helpers>
   --  <proofs>
   --  </proofs>

   --  <spec>
   function Sort (V : Vectors.Vector) return Vectors.Vector
     with Post => Is_Sorted (Sort'Result)
       and then Vectors.Last_Index (Sort'Result) = Vectors.Last_Index (V);
   --  Return a nondecreasing permutation of V.
   --  @param V One-based input vector; equal values occupy distinct positions.
   --  @return A vector of the same length with the same values in
   --  nondecreasing order.
   function Witness_Permutation (V : Vectors.Vector) return
     Permutations.Sequence
     with Ghost,
       Post => Is_Permutation (V, Sort (V), Witness_Permutation'Result);
   --  Return the index permutation relating V to its sorted result.
   --  @param V One-based input vector; equal values occupy distinct positions.
   --  @return Each output element's distinct one-based position in V.
   --  </spec>
end Merge_Sort;

package body Merge_Sort with SPARK_Mode is
   --  <code>
   function Sort (V : Vectors.Vector) return Vectors.Vector is
   begin
      raise Program_Error;
      return Vectors.Empty_Vector;
   end Sort;

   function Witness_Permutation (V : Vectors.Vector) return
     Permutations.Sequence is
   begin
      raise Program_Error;
      return Permutations.Empty_Sequence;
   end Witness_Permutation;
   --  </code>
end Merge_Sort;
