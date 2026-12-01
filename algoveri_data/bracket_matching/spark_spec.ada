with Interfaces;
with SPARK.Big_Integers; use SPARK.Big_Integers;
with SPARK.Containers.Formal.Unbounded_Vectors;

package Bracket_Matching with SPARK_Mode is
   --  Parenthesis matching over byte sequences.
   --  <preamble>
   subtype U8 is Interfaces.Unsigned_8;
   --  The full unsigned byte range.
   use type U8;
   package Vectors is new SPARK.Containers.Formal.Unbounded_Vectors
     (Index_Type => Positive, Element_Type => U8);
   --  One-based storage of input bytes.
   function Char_Weight (C : U8) return Integer is
     (if C = 40 then 1 elsif C = 41 then -1 else 0);
   --  Return one for an opening parenthesis, minus one for a closing one.
   function Total_Weight (S : Vectors.Vector; Count : Natural)
      return Big_Integer is
     (if Count = 0 then 0
      else Total_Weight (S, Count - 1)
        + To_Big_Integer (Char_Weight (Vectors.Element (S, Count))))
     with Pre => Count <= Vectors.Last_Index (S),
       Subprogram_Variant => (Decreases => Count);
   --  Return the mathematical sum of the first Count byte weights.
   function Valid_Prefix_Weights (S : Vectors.Vector) return Boolean is
     (for all I in 0 .. Vectors.Last_Index (S) => Total_Weight (S, I) >= 0);
   --  Return whether every prefix has nonnegative balance.
   function Is_Matched (S : Vectors.Vector) return Boolean is
     (Total_Weight (S, Vectors.Last_Index (S)) = 0
      and then Valid_Prefix_Weights (S));
   --  Return whether all parentheses match in their original order.
   --  </preamble>

   --  <helpers>
   --  </helpers>
   --  <proofs>
   --  </proofs>

   --  <spec>
   function Bracket_Match (S : Vectors.Vector) return Boolean
     with Pre => Vectors.Last_Index (S) <= 1_000_000,
       Post => Bracket_Match'Result = Is_Matched (S);
   --  Return whether S has zero final balance and nonnegative prefix balances.
   --  </spec>
end Bracket_Matching;

package body Bracket_Matching with SPARK_Mode is
   --  <code>
   function Bracket_Match (S : Vectors.Vector) return Boolean is
   begin
      raise Program_Error;
      return False;
   end Bracket_Match;
   --  </code>
end Bracket_Matching;
