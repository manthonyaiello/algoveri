with SPARK.Big_Integers; use SPARK.Big_Integers;
with SPARK.Containers.Formal.Unbounded_Vectors;
with SPARK.Containers.Functional.Infinite_Sequences;

package Quick_Sort with SPARK_Mode is
   --  Sorting signed 32-bit values with an index-permutation certificate.

   --  <preamble>
   type Int32 is range -2 ** 31 .. 2 ** 31 - 1;
   --  The Verus i32 element range.
   package Vectors is new SPARK.Containers.Formal.Unbounded_Vectors
     (Index_Type => Positive, Element_Type => Int32);
   --  One-based storage for the input and output vectors.
   package Permutations is new SPARK.Containers.Functional.Infinite_Sequences
     (Element_Type => Big_Integer, Use_Logical_Equality => True);
   --  Mathematical sequences of zero-based original indices.
   function Is_Sorted (V : Vectors.Vector) return Boolean is
     (for all I in 1 .. Vectors.Last_Index (V) =>
        (for all J in I .. Vectors.Last_Index (V) =>
           Vectors.Element (V, I) <= Vectors.Element (V, J)));
   --  Return whether all earlier values are at most all later values.
   --  @param V One-based input vector; equal values occupy distinct positions.
   --  @return True for nondecreasing values, including empty input.
   function Is_Valid_Index_Permutation
     (P : Permutations.Sequence; N : Natural) return Boolean is
     (Permutations.Length (P) = To_Big_Integer (N)
      and then (for all I in 1 .. N =>
        In_Range (Permutations.Get (P, To_Big_Integer (I)), 0,
                  To_Big_Integer (N) - 1))
      and then (for all I in 1 .. N =>
        (for all J in I .. N =>
           (if I < J then
              Permutations.Get (P, To_Big_Integer (I)) /=
              Permutations.Get (P, To_Big_Integer (J)))))) with Ghost;
   --  Return whether P is a bijection of the N original indices.
   --  @param P Zero-based source positions stored at one-based sequence
   --  positions.
   --  @param N Number of original positions; zero requires an empty
   --  permutation.
   --  @return True when P lists every position from zero through N - 1 exactly
   --  once.
   function Matches
     (Before, After : Vectors.Vector; P : Permutations.Sequence)
      return Boolean is
     (Is_Valid_Index_Permutation (P, Vectors.Last_Index (Before))
      and then Vectors.Last_Index (Before) = Vectors.Last_Index (After)
      and then (for all I in 1 .. Vectors.Last_Index (After) =>
        Vectors.Element (After, I) = Vectors.Element
          (Before, To_Integer (Permutations.Get (P, To_Big_Integer (I))) + 1)))
     with Ghost;
   --  Return whether P maps each output value to its original position.
   --  @param Before Original vector indexed from one.
   --  @param After Candidate vector paired with Before through P.
   --  @param P Zero-based source positions stored at one-based sequence
   --  positions.
   --  @return True when P bijectively pairs equal values in Before and After.
   --  </preamble>
   --  <helpers>
   --  </helpers>
   --  <proofs>
   --  </proofs>
   --  <spec>
   function Sort (V : Vectors.Vector) return Vectors.Vector
     with Post => Is_Sorted (Sort'Result);
   --  Return the values of V in nondecreasing order.
   --  @param V One-based input vector; equal values occupy distinct positions.
   --  @return The same values and multiplicities in nondecreasing order.
   function Witness_Permutation (V : Vectors.Vector)
      return Permutations.Sequence
     with Ghost,
       Post => Matches (V, Sort (V), Witness_Permutation'Result);
   --  Return a permutation relating Sort (V) to V.
   --  @param V One-based input vector; equal values occupy distinct positions.
   --  @return Zero-based original positions certifying the values of Sort (V).
   --  </spec>
end Quick_Sort;

package body Quick_Sort with SPARK_Mode is
   --  <code>
   function Sort (V : Vectors.Vector) return Vectors.Vector is
   begin
      raise Program_Error;
      return Vectors.Empty_Vector;
   end Sort;
   function Witness_Permutation (V : Vectors.Vector)
      return Permutations.Sequence is
   begin
      raise Program_Error;
      return Permutations.Empty_Sequence;
   end Witness_Permutation;
   --  </code>
end Quick_Sort;
