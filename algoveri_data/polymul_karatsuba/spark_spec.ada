with Interfaces;
with SPARK.Big_Integers; use SPARK.Big_Integers;
with SPARK.Containers.Formal.Unbounded_Vectors;

package Polymul_Karatsuba with SPARK_Mode is
   --  Polynomial multiplication of equally sized power-of-two inputs.

   --  <preamble>
   subtype I64 is Interfaces.Integer_64;
   --  Signed 64-bit input and output coefficients.
   use type I64;
   package Integers is new Signed_Conversions (I64);
   --  Mathematical interpretation of machine coefficients.
   package Vectors is new SPARK.Containers.Formal.Unbounded_Vectors
     (Index_Type => Positive, Element_Type => I64);
   --  Coefficient vectors in ascending degree order, indexed from one.

   function Is_Power_Of_2 (N : Natural) return Boolean is
     (if N = 0 then False
      elsif N = 1 then True
      else N mod 2 = 0 and then Is_Power_Of_2 (N / 2))
     with Subprogram_Variant => (Decreases => N);
   --  Return whether N is a positive power of two.
   --  @param N Candidate positive power of two; zero must be rejected.
   --  @return True for 1, 2, 4 and subsequent powers; False for zero.

   function Coeffs_Bounded (S : Vectors.Vector) return Boolean is
     (for all I in 1 .. Vectors.Last_Index (S) =>
        Vectors.Element (S, I) in -1_000_000 .. 1_000_000);
   --  Return whether every coefficient has absolute value at most one million.
   --  @param S Signed coefficients whose magnitude is bounded independently.
   --  @return True for coefficients in the inclusive range -1,000,000 through
   --  1,000,000.

   function Spec_Convolution_Sum
     (A, B : Vectors.Vector; K : Natural; Current_I : Integer)
      return Big_Integer is
     (if Current_I < 0 then 0
      else
        (if Current_I < Vectors.Last_Index (A)
           and then K - Current_I >= 0
           and then K - Current_I < Vectors.Last_Index (B)
         then Integers.To_Big_Integer (Vectors.Element (A, Current_I + 1))
           * Integers.To_Big_Integer (Vectors.Element (B, K - Current_I + 1))
         else 0)
        + Spec_Convolution_Sum (A, B, K, Current_I - 1))
     with Ghost, Subprogram_Variant => (Decreases => Current_I);
   --  Sum A[i] * B[K-i] for zero-based indices i from zero through Current_I.
   --  @param A First polynomial's coefficients; storage position I represents
   --  degree I - 1.
   --  @param B Second polynomial's coefficients in the same ascending-degree
   --  convention.
   --  @param K Zero-based degree of the product coefficient.
   --  @param Current_I Inclusive upper bound on first-polynomial degrees; a
   --  negative bound selects no terms.
   --  @return Sum of degree-K products through Current_I; out-of-range
   --  coefficients contribute zero.

   function Spec_Poly_Mul_Coeff
     (A, B : Vectors.Vector; K : Natural) return Big_Integer is
     (Spec_Convolution_Sum (A, B, K, K)) with Ghost;
   --  Return the mathematical coefficient of degree K in the product.
   --  @param A First polynomial's coefficients; storage position I represents
   --  degree I - 1.
   --  @param B Second polynomial's coefficients in the same ascending-degree
   --  convention.
   --  @param K Zero-based degree of the product coefficient.
   --  @return Mathematical sum of all input-coefficient products whose degrees
   --  add to K.
   --  </preamble>

   --  <helpers>
   --  </helpers>
   --  <proofs>
   --  </proofs>

   --  <spec>
   function Poly_Multiply (A, B : Vectors.Vector) return Vectors.Vector
     with Pre => Vectors.Last_Index (A) > 0
       and then Vectors.Last_Index (B) > 0
       and then Vectors.Last_Index (A) <= 1000
       and then Vectors.Last_Index (B) <= 1000 - Vectors.Last_Index (A)
       and then Is_Power_Of_2 (Vectors.Last_Index (A))
       and then Is_Power_Of_2 (Vectors.Last_Index (B))
       and then Vectors.Last_Index (A) = Vectors.Last_Index (B)
       and then Coeffs_Bounded (A)
       and then Coeffs_Bounded (B),
       Post => Vectors.Last_Index (Poly_Multiply'Result)
         = Vectors.Last_Index (A) + Vectors.Last_Index (B) - 1
       and then
         (for all K in 0 .. Vectors.Last_Index (Poly_Multiply'Result) - 1 =>
            Integers.To_Big_Integer
              (Vectors.Element (Poly_Multiply'Result, K + 1))
            = Spec_Poly_Mul_Coeff (A, B, K));
   --  Return the convolution of A and B in ascending degree order.
   --  @param A First polynomial's coefficients; storage position I represents
   --  degree I - 1.
   --  @param B Second polynomial's coefficients in the same ascending-degree
   --  convention.
   --  @return Sum of the input lengths minus one in ascending degree order,
   --  retaining zero coefficients.
   --  </spec>
end Polymul_Karatsuba;

package body Polymul_Karatsuba with SPARK_Mode is
   --  <code>
   function Poly_Multiply (A, B : Vectors.Vector) return Vectors.Vector is
   begin
      raise Program_Error;
      return Vectors.Empty_Vector;
   end Poly_Multiply;
   --  </code>
end Polymul_Karatsuba;
