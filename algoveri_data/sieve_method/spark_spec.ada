with Interfaces;
with SPARK.Containers.Formal.Unbounded_Vectors;

package Sieve_Method with SPARK_Mode is
   --  Primality flags for the half-open interval [0, N).

   --  <preamble>
   subtype Usize is Interfaces.Unsigned_64;
   --  The full Verus 64-bit machine size range.
   use type Usize;
   package Vectors is new SPARK.Containers.Formal.Unbounded_Vectors
     (Index_Type => Positive, Element_Type => Boolean);
   --  One-based storage for zero-based primality flags.
   function Divides (D : Positive; N : Natural) return Boolean is
     (N mod D = 0);
   --  Return whether D divides N.
   --  @param D Positive candidate divisor; zero is excluded by the type.
   --  @param N Candidate integer, or the exclusive limit for the returned
   --  flags.
   --  @return True exactly when N has zero remainder upon division by D.
   function Is_Prime (N : Natural) return Boolean is
     (N > 1 and then
        (for all D in 2 .. N - 1 => not Divides (D, N)));
   --  Return whether N exceeds one and has no proper divisor above one.
   --  @param N Candidate integer, or the exclusive limit for the returned
   --  flags.
   --  @return True for prime integers; zero and one are rejected.
   --  </preamble>

   --  <helpers>
   --  </helpers>
   --  <proofs>
   --  </proofs>

   --  <spec>
   function Sieve_Of_Eratosthenes (N : Usize) return Vectors.Vector
     with Pre => N <= 100_000,
       Post => Vectors.Last_Index (Sieve_Of_Eratosthenes'Result) = Natural (N)
         and then
           (for all I in 1 .. Vectors.Last_Index
             (Sieve_Of_Eratosthenes'Result) =>
              Vectors.Element (Sieve_Of_Eratosthenes'Result, I) = Is_Prime (I
                - 1));
   --  Return one flag per integer below N, true exactly at prime integers.
   --  @param N Candidate integer, or the exclusive limit for the returned
   --  flags.
   --  @return N flags, with one-based position I describing integer I - 1.
   --  </spec>
end Sieve_Method;

package body Sieve_Method with SPARK_Mode is
   --  <code>
   function Sieve_Of_Eratosthenes (N : Usize) return Vectors.Vector is
   begin
      raise Program_Error;
      return Vectors.Empty_Vector;
   end Sieve_Of_Eratosthenes;
   --  </code>
end Sieve_Method;
