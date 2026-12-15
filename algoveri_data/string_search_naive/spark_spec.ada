with Interfaces;
with SPARK.Containers.Formal.Unbounded_Vectors;

package String_Search_Naive with SPARK_Mode is
   --  Byte-pattern search returning all matching zero-based offsets.

   --  <preamble>
   subtype Byte is Interfaces.Unsigned_8;
   --  The full Verus u8 range.
   subtype Usize is Interfaces.Unsigned_64;
   --  The full 64-bit Verus usize range.
   use type Byte, Usize;
   package Bytes is new SPARK.Containers.Formal.Unbounded_Vectors
     (Index_Type => Positive, Element_Type => Byte);
   --  Byte vectors with one-based storage indices.
   package Offsets is new SPARK.Containers.Formal.Unbounded_Vectors
     (Index_Type => Positive, Element_Type => Usize);
   --  Vectors of zero-based machine offsets.
   function Matches_At
     (Haystack, Needle : Bytes.Vector; Start : Usize) return Boolean is
     (Start <= Usize (Bytes.Last_Index (Haystack))
      and then Usize (Bytes.Last_Index (Needle))
        <= Usize (Bytes.Last_Index (Haystack)) - Start
      and then
        (for all J in 1 .. Bytes.Last_Index (Needle) =>
           Bytes.Element (Haystack, Natural (Start) + J)
             = Bytes.Element (Needle, J)));
   --  Return whether Needle matches Haystack at the zero-based Start.
   --  @param Haystack Text bytes in their original order.
   --  @param Needle Pattern bytes, including the empty pattern.
   --  @param Start Zero-based byte offset; an empty pattern also matches at
   --  the input end.
   --  @return True when Needle fits and equals the slice beginning at Start.
   --  </preamble>

   --  <helpers>
   --  </helpers>
   --  <proofs>
   --  </proofs>

   --  <spec>
   function Naive_Search
     (Haystack, Needle : Bytes.Vector) return Offsets.Vector
     with Pre => Bytes.Last_Index (Haystack) < 1_000_000
       and then Bytes.Last_Index (Needle) < 1_000_000,
       Post =>
         (for all K in 1 .. Offsets.Last_Index (Naive_Search'Result) =>
            Matches_At (Haystack, Needle,
                        Offsets.Element (Naive_Search'Result, K)))
         and then
           (for all I in 0 .. Bytes.Last_Index (Haystack) =>
              (if Matches_At (Haystack, Needle, Usize (I)) then
                 (for some K in
                    1 .. Offsets.Last_Index (Naive_Search'Result) =>
                    Offsets.Element (Naive_Search'Result, K) = Usize (I))));
   --  Return exactly the matching offsets, allowing arbitrary order and
   --  duplicates.
   --  @param Haystack Text bytes in their original order.
   --  @param Needle Pattern bytes, including the empty pattern.
   --  @return All matching zero-based offsets; ordering and duplicate entries
   --  are unrestricted.
   --  </spec>
end String_Search_Naive;

package body String_Search_Naive with SPARK_Mode is
   --  <code>
   function Naive_Search
     (Haystack, Needle : Bytes.Vector) return Offsets.Vector is
   begin
      raise Program_Error;
      return Offsets.Empty_Vector;
   end Naive_Search;
   --  </code>
end String_Search_Naive;
