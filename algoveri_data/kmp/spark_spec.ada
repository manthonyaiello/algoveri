with Interfaces;
with SPARK.Big_Integers; use SPARK.Big_Integers;
with SPARK.Containers.Formal.Unbounded_Vectors;

package Kmp with SPARK_Mode is
   --  All occurrences of a byte pattern in a byte text.

   --  <preamble>
   subtype U8 is Interfaces.Unsigned_8;
   --  The 8-bit machine byte.
   subtype Usize is Interfaces.Unsigned_64;
   --  The 64-bit machine index type.
   use type U8, Usize;
   package Sizes is new Unsigned_Conversions (Usize);
   --  Conversion of machine indices to mathematical integers.
   package Byte_Vectors is new SPARK.Containers.Formal.Unbounded_Vectors
     (Index_Type => Positive, Element_Type => U8);
   --  Byte strings, with one-based element indices.
   package Index_Vectors is new SPARK.Containers.Formal.Unbounded_Vectors
     (Index_Type => Positive, Element_Type => Usize);
   --  Vectors of zero-based match positions, with one-based element indices.
   function Matches_At
     (Haystack, Needle : Byte_Vectors.Vector; Start_Index : Big_Integer)
      return Boolean is
     (Start_Index >= 0
      and then Start_Index + To_Big_Integer (Byte_Vectors.Last_Index (Needle))
        <= To_Big_Integer (Byte_Vectors.Last_Index (Haystack))
      and then
        (for all I in 1 .. Byte_Vectors.Last_Index (Needle) =>
           Byte_Vectors.Element (Haystack, To_Integer (Start_Index) + I)
           = Byte_Vectors.Element (Needle, I)))
     with Ghost;
   --  Return whether Needle occurs in Haystack at the zero-based
   --  mathematical offset Start_Index.
   --  @param Haystack Text bytes in their original order.
   --  @param Needle Pattern bytes, including the empty pattern.
   --  @param Start_Index Candidate mathematical byte offset; negative offsets
   --  give False.
   --  @return True when Needle fits and matches at Start_Index.
   --  </preamble>

   --  <helpers>
   --  </helpers>
   --  <proofs>
   --  </proofs>

   --  <spec>
   function Kmp_Search
     (Haystack, Needle : Byte_Vectors.Vector) return Index_Vectors.Vector
     with Pre => Byte_Vectors.Last_Index (Haystack) < 1_000_000
         and then Byte_Vectors.Last_Index (Needle) < 1_000_000,
       Post =>
         (for all K in 1 .. Index_Vectors.Last_Index (Kmp_Search'Result) =>
            Matches_At
              (Haystack, Needle,
               Sizes.To_Big_Integer
                 (Index_Vectors.Element (Kmp_Search'Result, K))));
   --  Return the zero-based offsets at which Needle occurs in Haystack.
   --  The postcondition is soundness: every returned offset is a match.
   --  Lemma_Complete states completeness.
   --  @param Haystack Text bytes in their original order.
   --  @param Needle Pattern bytes, including the empty pattern.
   --  @return Every matching zero-based start offset, including overlapping
   --  and empty matches.

   procedure Lemma_Complete
     (Haystack, Needle : Byte_Vectors.Vector; I : Big_Integer)
     with Ghost,
       Always_Terminates,
       Pre => Byte_Vectors.Last_Index (Haystack) < 1_000_000
         and then Byte_Vectors.Last_Index (Needle) < 1_000_000
         and then Matches_At (Haystack, Needle, I),
       Post =>
         (for some K in
            1 .. Index_Vectors.Last_Index (Kmp_Search (Haystack, Needle)) =>
            Sizes.To_Big_Integer
              (Index_Vectors.Element (Kmp_Search (Haystack, Needle), K)) = I);
   --  Prove that any mathematical offset I at which Needle occurs in
   --  Haystack is among the offsets Kmp_Search returns.
   --  @param Haystack Text bytes in their original order.
   --  @param Needle Pattern bytes, including the empty pattern.
   --  @param I Zero-based mathematical offset of a valid occurrence.
   --  </spec>
end Kmp;

package body Kmp with SPARK_Mode is
   --  <code>
   function Kmp_Search
     (Haystack, Needle : Byte_Vectors.Vector) return Index_Vectors.Vector is
   begin
      raise Program_Error;
      return Index_Vectors.Empty_Vector;
   end Kmp_Search;

   procedure Lemma_Complete
     (Haystack, Needle : Byte_Vectors.Vector; I : Big_Integer) is
   begin
      raise Program_Error;
   end Lemma_Complete;
   --  </code>
end Kmp;
