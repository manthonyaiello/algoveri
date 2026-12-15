with Interfaces;
with SPARK.Containers.Formal.Unbounded_Vectors;

package Linear_Search with SPARK_Mode is
   --  Lower-bound search over a nondecreasing vector of signed integers.

   --  <preamble>
   subtype Int32 is Interfaces.Integer_32;
   --  Signed 32-bit vector elements and search targets.
   subtype Usize is Interfaces.Unsigned_64;
   --  The 64-bit unsigned machine index type.
   use type Int32, Usize;
   package Vectors is new SPARK.Containers.Formal.Unbounded_Vectors
     (Index_Type => Positive, Element_Type => Int32);
   --  One-based storage for the input vector.
   function Is_Sorted (Seq : Vectors.Vector) return Boolean is
     (for all I in 1 .. Vectors.Last_Index (Seq) =>
        (for all J in I .. Vectors.Last_Index (Seq) =>
           Vectors.Element (Seq, I) <= Vectors.Element (Seq, J)));
   --  Return whether Seq is nondecreasing.
   --  @param Seq One-based vector of input values; Lower_Bound requires
   --  nondecreasing order.
   --  @return True for nondecreasing values, including empty input.
   --  </preamble>

   --  <helpers>
   --  </helpers>
   --  <proofs>
   --  </proofs>

   --  <spec>
   function Lower_Bound (Seq : Vectors.Vector; Target : Int32) return Usize
     with Pre => Vectors.Last_Index (Seq) <= 16#7FFF_FFFF#
         and then Is_Sorted (Seq),
       Post => Lower_Bound'Result <= Usize (Vectors.Last_Index (Seq))
         and then
           (for all I in 1 .. Vectors.Last_Index (Seq) =>
              (if Usize (I) <= Lower_Bound'Result then
                 Vectors.Element (Seq, I) < Target))
         and then
           (for all I in 1 .. Vectors.Last_Index (Seq) =>
              (if Usize (I) > Lower_Bound'Result then
                 Vectors.Element (Seq, I) >= Target));
   --  Return the zero-based boundary between values below and at least Target.
   --  @param Seq One-based vector of input values; Lower_Bound requires
   --  nondecreasing order.
   --  @param Target Threshold; equal elements belong to the upper partition.
   --  @return Zero-based insertion position; the vector length denotes
   --  insertion at its end.
   --  </spec>
end Linear_Search;

package body Linear_Search with SPARK_Mode is
   --  <code>
   function Lower_Bound (Seq : Vectors.Vector; Target : Int32) return Usize is
   begin
      raise Program_Error;
      return 0;
   end Lower_Bound;
   --  </code>
end Linear_Search;
