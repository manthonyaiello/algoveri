with Interfaces;
with SPARK.Big_Integers; use SPARK.Big_Integers;

package Fast_Exponential with SPARK_Mode is
   --  Unsigned exponentiation with a representable mathematical result.

   --  <preamble>
   subtype U64 is Interfaces.Unsigned_64;
   --  The full Verus u64 range.
   use type U64;
   package Numbers is new Unsigned_Conversions (U64);
   --  Mathematical interpretation of unsigned machine values.
   function Spec_Pow (B : Big_Natural; E : U64) return Big_Natural is
     (if E = 0 then 1 else B * Spec_Pow (B, E - 1))
     with Ghost, Subprogram_Variant => (Decreases => E);
   --  Return B raised to E, with the zeroth power equal to one.
   --  @param B Nonnegative mathematical base.
   --  @param E Nonnegative integer exponent.
   --  @return Mathematical B raised to E, including 0 raised to 0 as one.
   --  </preamble>

   --  <helpers>
   --  </helpers>
   --  <proofs>
   --  </proofs>

   --  <spec>
   function Exponentiation (B, E : U64) return U64
     with Pre => Spec_Pow (Numbers.To_Big_Integer (B), E)
                   <= Numbers.To_Big_Integer (U64'Last),
       Post => Numbers.To_Big_Integer (Exponentiation'Result)
                 = Spec_Pow (Numbers.To_Big_Integer (B), E);
   --  Return the exact power when its mathematical value fits in u64.
   --  @param B Unsigned integer base.
   --  @param E Nonnegative integer exponent.
   --  @return The exact machine-integer power B raised to E.
   --  </spec>
end Fast_Exponential;
package body Fast_Exponential with SPARK_Mode is
   --  <code>
   function Exponentiation (B, E : U64) return U64 is
   begin
      raise Program_Error;
      return 0;
   end Exponentiation;
   --  </code>
end Fast_Exponential;
