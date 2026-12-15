with Interfaces;
with Ada.Numerics.Big_Numbers.Big_Integers;
use Ada.Numerics.Big_Numbers.Big_Integers;

package Discrete_Logarithm with SPARK_Mode is
   --  Least discrete logarithms in a bounded exponent range.

   --  <preamble>
   subtype U64 is Interfaces.Unsigned_64;
   --  The full Verus u64 input and result range.
   use type U64;
   package Numbers is new Unsigned_Conversions (U64);
   --  Mathematical interpretation of machine integers.
   type Optional_Exponent (Present : Boolean := False) is record
      case Present is
         when True =>
            Value : U64;
            --  The returned exponent.
         when False => null;
      end case;
   end record;
   --  An exponent or the absence of a solution.
   --  @field Present True when Value is available.
   function Spec_Pow_Mod (G, E, P : U64) return Valid_Big_Integer is
     (if E = 0 then 1
      else (Numbers.To_Big_Integer (G) * Spec_Pow_Mod (G, E - 1, P))
        mod Numbers.To_Big_Integer (P))
     with Ghost, Pre => P > 1,
       Subprogram_Variant => (Decreases => E);
   --  Return the recursively defined mathematical modular power.
   --  @param G Base of the modular power.
   --  @param E Nonnegative exponent.
   --  @param P Modulus, greater than one.
   --  @return G raised to E modulo P, with the zeroth power equal to one.
   function Is_Discrete_Log (G, H, P, X : U64) return Boolean is
     (Spec_Pow_Mod (G, X, P)
        = Numbers.To_Big_Integer (H) mod Numbers.To_Big_Integer (P))
     with Ghost, Pre => P > 1;
   --  Return whether X solves the modular-power equation.
   --  @param G Base of the modular power.
   --  @param H Target residue modulo P.
   --  @param P Modulus, greater than one.
   --  @param X Candidate exponent.
   --  @return True when G raised to X equals H modulo P.
   --  </preamble>

   --  <helpers>
   --  </helpers>
   --  <proofs>
   --  </proofs>

   --  <spec>
   function Discrete_Log_Naive (G, H, P : U64) return Optional_Exponent
     with Pre => P > 1,
       Post =>
         (if Discrete_Log_Naive'Result.Present then
            Is_Discrete_Log (G, H, P, Discrete_Log_Naive'Result.Value)
            and then Discrete_Log_Naive'Result.Value < P
            and then
              (for all K in U64 range 0 .. Discrete_Log_Naive'Result.Value =>
                 (if K < Discrete_Log_Naive'Result.Value then
                    not Is_Discrete_Log (G, H, P, K)))
          else
            (for all K in U64 range 0 .. P - 1 =>
               not Is_Discrete_Log (G, H, P, K)));
   --  Return the least solution below P, or None when none exists there.
   --  @param G Base of the modular power.
   --  @param H Target residue modulo P.
   --  @param P Modulus, greater than one.
   --  @return Least exponent in 0 through P - 1, or an absent exponent if none
   --  exists.
   --  </spec>
end Discrete_Logarithm;

package body Discrete_Logarithm with SPARK_Mode is
   --  <code>
   function Discrete_Log_Naive (G, H, P : U64) return Optional_Exponent is
   begin
      raise Program_Error;
      return (Present => False);
   end Discrete_Log_Naive;
   --  </code>
end Discrete_Logarithm;
