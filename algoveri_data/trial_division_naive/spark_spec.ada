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

   function Is_Prime (N : U64) return Boolean is
     (N > 1 and then
        (for all D in U64 range 2 .. N - 1 => not Divides (D, N)));
   --  Return whether N exceeds one and has no proper divisor above one.
   --  </preamble>

   --  <helpers>
   --  </helpers>
   --  <proofs>
   --  </proofs>

   --  <spec>
   function Check_Prime (N : U64) return Boolean
     with Post => Check_Prime'Result = Is_Prime (N);
   --  Return whether N is prime.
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
