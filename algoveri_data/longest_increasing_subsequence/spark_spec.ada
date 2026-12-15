with Interfaces;
with SPARK.Big_Integers; use SPARK.Big_Integers;
with SPARK.Containers.Functional.Vectors;
with SPARK.Containers.Functional.Infinite_Sequences;

package Longest_Increasing_Subsequence with SPARK_Mode is
   --  Maximum length of a strictly increasing subsequence.

   --  <preamble>
   subtype I32 is Interfaces.Integer_32;
   --  Input values with the Verus i32 range.
   subtype U64 is Interfaces.Unsigned_64;
   --  Result lengths with the Verus u64 range.
   use type I32;
   type Index is range 0 .. 16#7FFF_FFFF_FFFF_FFFF#;
   --  Lengths and storage positions up to the original length bound.
   subtype Positive_Index is Index range 1 .. Index'Last;
   --  One-based vector positions.
   package Positions is new Signed_Conversions (Index);
   --  Mathematical interpretation of storage positions.
   package Results is new Unsigned_Conversions (U64);
   --  Mathematical interpretation of result lengths.
   package Vectors is new SPARK.Containers.Functional.Vectors
     (Index_Type => Positive_Index, Element_Type => I32);
   --  SPARKlib input vectors; storage position I represents index I - 1.
   package Indices is new SPARK.Containers.Functional.Infinite_Sequences
     (Element_Type => Big_Integer, Use_Logical_Equality => True);
   --  Unbounded sequences of mathematical, zero-based input indices.

   function Is_Valid_IS
     (Seq : Vectors.Sequence; Sub : Indices.Sequence) return Boolean is
     ((for all K in Sub =>
         Indices.Get (Sub, K) >= 0
         and then Indices.Get (Sub, K)
           < Positions.To_Big_Integer (Vectors.Last (Seq)))
      and then
        (for all K in Sub =>
           (for all M in Sub =>
              (if K < M then
                 Indices.Get (Sub, K) < Indices.Get (Sub, M)
                 and then Vectors.Get
                   (Seq, Positions.From_Big_Integer (Indices.Get (Sub, K)) + 1)
                   < Vectors.Get
                   (Seq, Positions.From_Big_Integer (Indices.Get (Sub, M)) +
                     1)))))
     with Ghost;
   --  Return whether Sub has increasing in-range indices and strictly
   --  increasing input values at every ordered pair of its positions.
   --  @param Seq One-based input vector; equal values cannot both extend a
   --  strict increase.
   --  @param Sub Zero-based input positions stored in a one-based mathematical
   --  sequence.
   --  @return True for increasing in-range positions whose selected values
   --  strictly increase.
   --  </preamble>

   --  <helpers>
   --  </helpers>
   --  <proofs>
   --  </proofs>

   --  <spec>
   function LIS (Seq : Vectors.Sequence) return U64
     with Pre => Positions.To_Big_Integer (Vectors.Last (Seq))
         <= 16#7FFF_FFFF_FFFF_FFFF#;
   --  Return the maximum increasing-subsequence length, as characterized
   --  by Witness_Indices and Lemma_Upper_Bound.
   --  @param Seq One-based input vector; equal values cannot both extend a
   --  strict increase.
   --  @return Greatest strictly increasing-subsequence length, or zero for
   --  empty input.

   function Witness_Indices (Seq : Vectors.Sequence) return Indices.Sequence
     with Ghost,
       Pre => Positions.To_Big_Integer (Vectors.Last (Seq))
         <= 16#7FFF_FFFF_FFFF_FFFF#,
       Post => Is_Valid_IS (Seq, Witness_Indices'Result)
         and then Indices.Length (Witness_Indices'Result)
           = Results.To_Big_Integer (LIS (Seq));
   --  Return a valid increasing subsequence attaining the reported length.
   --  @param Seq One-based input vector; equal values cannot both extend a
   --  strict increase.
   --  @return In-range increasing positions selecting a subsequence of length
   --  Lis.

   procedure Lemma_Upper_Bound
     (Seq : Vectors.Sequence; Sub : Indices.Sequence)
     with Ghost, Always_Terminates => True,
       Pre => Positions.To_Big_Integer (Vectors.Last (Seq))
         <= 16#7FFF_FFFF_FFFF_FFFF#
         and then Is_Valid_IS (Seq, Sub) and then Indices.Length (Sub) > 0,
       Post => Indices.Length (Sub) <= Results.To_Big_Integer (LIS (Seq));
   --  Prove that every nonempty valid increasing subsequence has length
   --  at most the reported result.
   --  @param Seq One-based input vector; equal values cannot both extend a
   --  strict increase.
   --  @param Sub Zero-based input positions stored in a one-based mathematical
   --  sequence.
   --  </spec>
end Longest_Increasing_Subsequence;

package body Longest_Increasing_Subsequence with SPARK_Mode is
   --  <code>
   function LIS (Seq : Vectors.Sequence) return U64 is
   begin
      raise Program_Error;
      return 0;
   end LIS;

   function Witness_Indices (Seq : Vectors.Sequence) return Indices.Sequence is
   begin
      raise Program_Error;
      return Indices.Empty_Sequence;
   end Witness_Indices;

   procedure Lemma_Upper_Bound
     (Seq : Vectors.Sequence; Sub : Indices.Sequence) is
   begin
      raise Program_Error;
   end Lemma_Upper_Bound;
   --  </code>
end Longest_Increasing_Subsequence;
