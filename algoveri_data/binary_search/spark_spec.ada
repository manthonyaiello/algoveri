with SPARK.Containers.Formal.Unbounded_Vectors;

package Binary_Search with SPARK_Mode is
   --  Lower-bound search over signed 32-bit elements.

   --  <preamble>
   type Int32 is range -2 ** 31 .. 2 ** 31 - 1;
   --  Values represented by the Verus i32 type.
   package Vectors is new SPARK.Containers.Formal.Unbounded_Vectors
     (Index_Type => Positive, Element_Type => Int32);
   --  A vector with one-based element indices.
   function Is_Sorted (Seq : Vectors.Vector) return Boolean is
     (for all I in 1 .. Vectors.Last_Index (Seq) =>
        (for all J in I .. Vectors.Last_Index (Seq) =>
           Vectors.Element (Seq, I) <= Vectors.Element (Seq, J)));
   --  Return whether Seq is nondecreasing.
   --  @param Seq One-based input vector; element positions are positive.
   --  @return True for an empty, singleton or nondecreasing sequence.
   --  </preamble>

   --  <helpers>
   --  </helpers>
   --  <proofs>
   --  </proofs>

   --  <spec>
   procedure Lower_Bound
     (Seq : Vectors.Vector; Target : Int32; Result : out Natural)
     with Always_Terminates,
       Pre => Vectors.Last_Index (Seq) <= 16#7FFF_FFFF#
         and then Is_Sorted (Seq),
       Post =>
         Result <= Vectors.Last_Index (Seq)
         and then
           (for all I in 1 .. Vectors.Last_Index (Seq) =>
              (if I <= Result
               then Vectors.Element (Seq, I) < Target
               else Vectors.Element (Seq, I) >= Target));
   --  Return the zero-based boundary between values below and at least Target.
   --  @param Seq Nondecreasing vector indexed from one.
   --  @param Target Threshold; equal elements belong to the upper partition.
   --  @param Result Zero-based insertion position; the vector length denotes
   --  its end.
   --  </spec>
end Binary_Search;
package body Binary_Search with SPARK_Mode is
   --  <code>
   procedure Lower_Bound
     (Seq : Vectors.Vector; Target : Int32; Result : out Natural) is
   begin
      raise Program_Error;
   end Lower_Bound;
   --  </code>
end Binary_Search;
