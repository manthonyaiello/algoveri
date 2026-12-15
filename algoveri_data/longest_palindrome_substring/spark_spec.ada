with Interfaces;
with SPARK.Containers.Formal.Unbounded_Vectors;

package Longest_Palindrome_Substring with SPARK_Mode is
   --  Longest contiguous byte substring equal to its reversal.

   --  <preamble>
   subtype U8 is Interfaces.Unsigned_8;
   --  A byte in the Verus u8 range.
   use type U8;
   type Usize is range 0 .. 2 ** 64 - 1;
   --  A machine-sized unsigned substring offset or length.
   package Vectors is new SPARK.Containers.Formal.Unbounded_Vectors
     (Index_Type => Positive, Element_Type => U8);
   --  Byte sequences with one-based storage indices.
   type Substring is record
      Start : Usize;
      --  Zero-based start offset.
      Length : Usize;
      --  Number of bytes in the substring.
   end record;
   --  A half-open substring represented by its start and length.
   function Is_Valid_Subrange
     (S : Vectors.Vector; Start, Length : Usize) return Boolean is
     (Start <= Usize (Vectors.Last_Index (S))
      and then Length <= Usize (Vectors.Last_Index (S)) - Start);
   --  Return whether the substring lies within S.
   --  @param S One-based byte vector; substring offsets are zero based.
   --  @param Start Zero-based substring start; the input length allows an
   --  empty suffix.
   --  @param Length Substring byte count; zero denotes an empty palindrome.
   --  @return True when Start and Length describe a substring within S.
   function Is_Palindrome
     (S : Vectors.Vector; Start, Length : Usize) return Boolean is
     (for all I in 1 .. Natural (Length) =>
        Vectors.Element (S, Natural (Start) + I)
          = Vectors.Element (S, Natural (Start) + Natural (Length) - I + 1))
     with Pre => Is_Valid_Subrange (S, Start, Length);
   --  Return whether symmetric bytes of the substring agree.
   --  @param S One-based byte vector; substring offsets are zero based.
   --  @param Start Zero-based substring start; the input length allows an
   --  empty suffix.
   --  @param Length Substring byte count; zero denotes an empty palindrome.
   --  @return True when the substring equals its reversal, including the empty
   --  substring.
   --  </preamble>

   --  <helpers>
   --  </helpers>
   --  <proofs>
   --  </proofs>

   --  <spec>
   function Longest_Palindromic_Substring (S : Vectors.Vector) return Substring
     with Pre => Vectors.Last_Index (S) <= 1_000_000,
       Post => Is_Valid_Subrange
         (S, Longest_Palindromic_Substring'Result.Start,
          Longest_Palindromic_Substring'Result.Length)
         and then Is_Palindrome
           (S, Longest_Palindromic_Substring'Result.Start,
            Longest_Palindromic_Substring'Result.Length)
         and then
           (for all L in 0 .. Vectors.Last_Index (S) =>
              (for all A in 0 .. Vectors.Last_Index (S) - L =>
                 (if Is_Palindrome (S, Usize (A), Usize (L)) then
                    Usize (L) <=
                      Longest_Palindromic_Substring'Result.Length)));
   --  Return a longest palindromic substring, allowing any maximizing start.
   --  @param S One-based byte vector; substring offsets are zero based.
   --  @return Start and Length of a longest palindrome; any maximizing start
   --  is allowed.
   --  </spec>
end Longest_Palindrome_Substring;

package body Longest_Palindrome_Substring with SPARK_Mode is
   --  <code>
   function Longest_Palindromic_Substring (S : Vectors.Vector) return
     Substring is
   begin
      raise Program_Error;
      return (Start => 0, Length => 0);
   end Longest_Palindromic_Substring;
   --  </code>
end Longest_Palindrome_Substring;
