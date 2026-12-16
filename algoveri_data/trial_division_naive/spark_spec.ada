with Interfaces;

package Trial_Division_Naive with SPARK_Mode is
   --  Primality by trial division over unsigned 64-bit inputs.

   --  <preamble>
   subtype U64 is Interfaces.Unsigned_64;
   --  The full Verus u64 input range.
   use type U64;

   function Divides (D, N : U64) return Boolean is
     (N mod D = 0)
     with Pre => D /= 0;
   --  Return whether nonzero D divides N.
   --  @param D Nonzero candidate divisor, as required by Pre.
   --  @param N Unsigned 64-bit candidate; zero and one are valid inputs.
   --  @return True exactly when N has zero remainder upon division by D.

   function Is_Prime (N : U64) return Boolean is
     (N > 1 and then
        (for all D in U64 range 2 .. N - 1 => not Divides (D, N)));
   --  Return whether N exceeds one and has no proper divisor above one.
   --  @param N Unsigned 64-bit candidate; zero and one are valid inputs.
   --  @return True for prime integers; zero and one are rejected.
   --  </preamble>

   --  <helpers>
   --  </helpers>
   --  <proofs>
   --  </proofs>

   --  <spec>
   function Check_Prime (N : U64) return Boolean
     with Post => Check_Prime'Result = Is_Prime (N);
   --  Return whether N is prime.
   --  @param N Unsigned 64-bit candidate; zero and one are valid inputs.
   --  @return True exactly for prime inputs throughout the unsigned 64-bit
   --  range.
   --  </spec>
end Trial_Division_Naive;

package body Trial_Division_Naive with SPARK_Mode is
   --  <code>
   function Check_Prime (N : U64) return Boolean is
   begin
      raise Program_Error;
      return False;
   end Check_Prime;
   --  </code>
end Trial_Division_Naive;
