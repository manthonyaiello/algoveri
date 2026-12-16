with Interfaces;
with SPARK.Big_Integers; use SPARK.Big_Integers;
with SPARK.Containers.Formal.Unbounded_Vectors;

package Polymul_Naive with SPARK_Mode is
   --  Naive convolution of signed 64-bit polynomial coefficients.

   --  <preamble>
   subtype I64 is Interfaces.Integer_64;
   --  The full Verus i64 coefficient range.
   use type I64;
   package Numbers is new Signed_Conversions (I64);
   --  Mathematical interpretation of machine coefficients.
   package Vectors is new SPARK.Containers.Formal.Unbounded_Vectors
     (Index_Type => Positive, Element_Type => I64);
   --  One-based storage of coefficients in ascending degree order.
   function Coeffs_Bounded (V : Vectors.Vector) return Boolean is
     (for all I in 1 .. Vectors.Last_Index (V) =>
        Vectors.Element (V, I) in -1_000_000 .. 1_000_000);
   --  Return whether each coefficient has magnitude at most one million.
   --  @param V Signed coefficients whose magnitude is bounded independently.
   --  @return True for coefficients in the inclusive range -1,000,000 through
   --  1,000,000.
   function Convolution_Sum
     (A, B : Vectors.Vector; K, Count : Natural) return Big_Integer is
     (if Count = 0 then 0
      else Convolution_Sum (A, B, K, Count - 1)
        + (if Count <= Vectors.Last_Index (A)
              and then K - (Count - 1) < Vectors.Last_Index (B)
           then Numbers.To_Big_Integer (Vectors.Element (A, Count))
             * Numbers.To_Big_Integer
                 (Vectors.Element (B, K - (Count - 1) + 1))
           else 0))
     with Ghost,
       Pre => K < Natural'Last and then Count <= K + 1,
       Subprogram_Variant => (Decreases => Count);
   --  Sum terms a[i]*b[k-i] for zero-based i below Count, omitting
   --  out-of-range input positions; Count is current_i + 1.
   --  @param A First polynomial's coefficients; storage position I represents
   --  degree I - 1.
   --  @param B Second polynomial's coefficients in the same ascending-degree
   --  convention.
   --  @param K Zero-based degree of the product coefficient.
   --  @param Count Number of first-polynomial degrees included, starting with
   --  degree zero.
   --  @return Sum of Count degree-K products; out-of-range coefficients
   --  contribute zero.
   function Poly_Mul_Coeff
     (A, B : Vectors.Vector; K : Natural) return Big_Integer is
     (Convolution_Sum (A, B, K, K + 1))
     with Ghost, Pre => K < Natural'Last;
   --  Return the mathematical convolution coefficient at zero-based degree K.
   --  @param A First polynomial's coefficients; storage position I represents
   --  degree I - 1.
   --  @param B Second polynomial's coefficients in the same ascending-degree
   --  convention.
   --  @param K Zero-based degree of the product coefficient.
   --  @return Mathematical sum of all coefficient products whose degrees add
   --  to K.
   --  </preamble>

   --  <helpers>
   --  </helpers>
   --  <proofs>
   --  </proofs>

   --  <spec>
   function Poly_Multiply (A, B : Vectors.Vector) return Vectors.Vector
     with Pre => Vectors.Last_Index (A) > 0
       and then Vectors.Last_Index (B) > 0
       and then Vectors.Last_Index (A) <= 1000 - Vectors.Last_Index (B)
       and then Coeffs_Bounded (A) and then Coeffs_Bounded (B),
       Post => Vectors.Last_Index (Poly_Multiply'Result)
           = Vectors.Last_Index (A) + Vectors.Last_Index (B) - 1
         and then
           (for all K in 1 .. Vectors.Last_Index (Poly_Multiply'Result) =>
              Numbers.To_Big_Integer
                (Vectors.Element (Poly_Multiply'Result, K))
                = Poly_Mul_Coeff (A, B, K - 1));
   --  Return the polynomial product in ascending degree order.
   --  @param A First polynomial's coefficients; storage position I represents
   --  degree I - 1.
   --  @param B Second polynomial's coefficients in the same ascending-degree
   --  convention.
   --  @return Sum of the input lengths minus one in ascending degree order,
   --  retaining zero coefficients.
   --  </spec>
end Polymul_Naive;

package body Polymul_Naive with SPARK_Mode is
   --  <code>
   function Poly_Multiply (A, B : Vectors.Vector) return Vectors.Vector is
   begin
      raise Program_Error;
      return Vectors.Empty_Vector;
   end Poly_Multiply;
   --  </code>
end Polymul_Naive;
