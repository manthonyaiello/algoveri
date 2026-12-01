with Interfaces;
with SPARK.Big_Integers; use SPARK.Big_Integers;

package Gcd with SPARK_Mode is
   --  Greatest common divisor of unsigned 64-bit integers.

   --  <preamble>
   subtype U64 is Interfaces.Unsigned_64;
   --  The full Verus u64 range.
   use type U64;
   package Numbers is new Unsigned_Conversions (U64);
   --  Mathematical interpretation of machine integers.
   function Divides (D, N : Big_Integer) return Boolean is
     (D >= 0 and then N >= 0
      and then (if D = 0 then N = 0 else N mod D = 0))
     with Ghost;
   --  Return whether N is a nonnegative integer multiple of D.
   --  </preamble>

   --  <helpers>
   --  </helpers>
   --  <proofs>
   --  </proofs>

   --  <spec>
   function Compute_Gcd (A, B : U64) return U64
     with Post =>
       (if A = 0 and then B = 0 then Compute_Gcd'Result = 0
        else Compute_Gcd'Result > 0);
   --  Return the greatest common divisor, with zero for two zero inputs.

   function Witness_Factor
     (A, B : U64; First : Boolean) return Big_Integer
     with Ghost,
       Post => Witness_Factor'Result >= 0
         and then Numbers.To_Big_Integer (Compute_Gcd (A, B))
           * Witness_Factor'Result
           = Numbers.To_Big_Integer (if First then A else B);
   --  Return a nonnegative factor expressing either input as a multiple
   --  of the reported divisor.

   procedure Lemma_Greatest (A, B : U64; D : Big_Integer)
     with Ghost, Always_Terminates,
       Pre => D >= 0,
       Post =>
         (if (A /= 0 or else B /= 0)
            and then Divides (D, Numbers.To_Big_Integer (A))
            and then Divides (D, Numbers.To_Big_Integer (B))
          then D <= Numbers.To_Big_Integer (Compute_Gcd (A, B)));
   --  Prove that every common natural divisor is at most the result
   --  when at least one input is nonzero.
   --  </spec>
end Gcd;

package body Gcd with SPARK_Mode is
   --  <code>
   function Compute_Gcd (A, B : U64) return U64 is
   begin
      raise Program_Error;
      return 0;
   end Compute_Gcd;

   function Witness_Factor
     (A, B : U64; First : Boolean) return Big_Integer is
   begin
      raise Program_Error;
      return 0;
   end Witness_Factor;

   procedure Lemma_Greatest (A, B : U64; D : Big_Integer) is
   begin
      raise Program_Error;
   end Lemma_Greatest;
   --  </code>
end Gcd;
