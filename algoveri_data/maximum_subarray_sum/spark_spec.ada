with Interfaces;
with SPARK.Big_Integers; use SPARK.Big_Integers;
with SPARK.Containers.Formal.Unbounded_Vectors;

package Maximum_Subarray_Sum with SPARK_Mode is
   --  Maximum sum of a contiguous subarray, including the empty subarray.

   --  <preamble>
   subtype I32 is Interfaces.Integer_32;
   --  Signed 32-bit input elements.
   subtype I64 is Interfaces.Integer_64;
   --  Signed 64-bit returned sum.
   use type I32;
   package Vectors is new SPARK.Containers.Formal.Unbounded_Vectors
     (Index_Type => Positive, Element_Type => I32);
   --  One-based storage for the input vector.
   package Numbers is new Signed_Conversions (I64);
   --  Mathematical interpretation of signed machine integers.
   function Spec_Sum
     (Seq : Vectors.Vector; First, Last : Natural) return Big_Integer is
     (if First >= Last then 0
      else Numbers.To_Big_Integer (I64 (Vectors.Element (Seq, Last)))
        + Spec_Sum (Seq, First, Last - 1))
     with Ghost,
       Pre => First <= Last and then Last <= Vectors.Last_Index (Seq),
       Subprogram_Variant => (Decreases => Last - First);
   --  Return the mathematical sum over the zero-based interval [First, Last).
   --  @param Seq One-based signed input vector; sum endpoints are zero based.
   --  @param First Inclusive zero-based start of the interval.
   --  @param Last Exclusive zero-based end; equality with First selects an
   --  empty interval.
   --  @return Mathematical interval sum, or zero for an empty interval.
   --  </preamble>

   --  <helpers>
   --  </helpers>
   --  <proofs>
   --  </proofs>

   --  <spec>
   function Max_Subarray_Sum (Seq : Vectors.Vector) return I64
     with Pre => Vectors.Last_Index (Seq) in 1 .. 100_000,
       Post =>
         (for all I in 0 .. Vectors.Last_Index (Seq) =>
            (for all J in I .. Vectors.Last_Index (Seq) =>
               Spec_Sum (Seq, I, J)
                 <= Numbers.To_Big_Integer (Max_Subarray_Sum'Result)))
         and then
           (for some I in 0 .. Vectors.Last_Index (Seq) =>
              (for some J in I .. Vectors.Last_Index (Seq) =>
                 Spec_Sum (Seq, I, J)
                   = Numbers.To_Big_Integer (Max_Subarray_Sum'Result)));
   --  Return an attained upper bound on every contiguous subarray sum.
   --  @param Seq One-based signed input vector; sum endpoints are zero based.
   --  @return Largest contiguous sum, with zero attained by the empty
   --  subarray.
   --  </spec>
end Maximum_Subarray_Sum;

package body Maximum_Subarray_Sum with SPARK_Mode is
   --  <code>
   function Max_Subarray_Sum (Seq : Vectors.Vector) return I64 is
   begin
      raise Program_Error;
      return 0;
   end Max_Subarray_Sum;
   --  </code>
end Maximum_Subarray_Sum;
