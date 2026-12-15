with Interfaces;
with SPARK.Big_Integers; use SPARK.Big_Integers;
with SPARK.Containers.Formal.Unbounded_Vectors;

package Longest_Common_Subsequence with SPARK_Mode is
   --  Longest common subsequence length for Unicode scalar sequences.

   --  Candidate acceptance requires a complete termination proof.
   --  SPARK functions require termination without an additional aspect.

   --  <preamble>
   subtype Usize is Interfaces.Unsigned_64;
   --  The full 64-bit Verus usize range.

   package Usize_Numbers is new Unsigned_Conversions (Usize);
   --  Mathematical interpretation of the returned machine integer.
   type Scalar is range 0 .. 16#10_FFFF#
     with Size => 32,
       Static_Predicate => Scalar not in 16#D800# .. 16#DFFF#;
   --  Unicode scalar values represented by Verus char.
   package Vectors is new SPARK.Containers.Formal.Unbounded_Vectors
     (Index_Type => Positive, Element_Type => Scalar);
   --  One-based SPARKlib vectors of Unicode scalar values.
   package Sequences renames Vectors.Formal_Model.M;
   --  The SPARKlib sequence model of the input vectors.
   function Max (A, B : Big_Integer) return Big_Integer is
     (if A > B then A else B)
     with Ghost;
   --  Return the greater mathematical integer.
   --  @param A First mathematical integer, potentially negative.
   --  @param B Second mathematical integer, potentially negative.
   --  @return A when A is at least B; otherwise B.
   function Lcs_Spec
     (S, T : Sequences.Sequence; N, M : Natural) return Big_Integer is
     (if N = 0 or else M = 0 then 0
      elsif Sequences.Get (S, N) = Sequences.Get (T, M) then
         1 + Lcs_Spec (S, T, N - 1, M - 1)
      else Max (Lcs_Spec (S, T, N - 1, M),
                Lcs_Spec (S, T, N, M - 1)))
     with Ghost,
       Pre => N <= Sequences.Last (S) and then M <= Sequences.Last (T),
       Subprogram_Variant => (Decreases => N, Decreases => M);
   --  Measure the longest common subsequence of two byte prefixes.
   --  @param S First byte sequence, indexed from one.
   --  @param T Second byte sequence, indexed from one.
   --  @param N Number of leading bytes of S included in the specification.
   --  @param M Number of leading bytes of T included in the specification.
   --  @return Longest common-subsequence length of the chosen prefixes; zero
   --  for an empty prefix.
   --  </preamble>

   --  <helpers>
   --  </helpers>
   --  <proofs>
   --  </proofs>

   --  <spec>
   function Solve (S, T : Vectors.Vector) return Usize
     with Pre => Vectors.Last_Index (S) <= 3000
         and then Vectors.Last_Index (T) <= 3000,
       Post => Usize_Numbers.To_Big_Integer (Solve'Result)
         = Lcs_Spec (Vectors.Formal_Model.Model (S),
                     Vectors.Formal_Model.Model (T),
                     Vectors.Last_Index (S), Vectors.Last_Index (T));
   --  Return the length of a longest common subsequence of S and T.
   --  @param S First byte sequence, indexed from one.
   --  @param T Second byte sequence, indexed from one.
   --  @return Greatest number of bytes common to S and T in subsequence order.
   --  </spec>
end Longest_Common_Subsequence;

package body Longest_Common_Subsequence with SPARK_Mode is
   --  <code>
   function Solve (S, T : Vectors.Vector) return Usize is
   begin
      raise Program_Error;
      return 0;
   end Solve;
   --  </code>
end Longest_Common_Subsequence;
