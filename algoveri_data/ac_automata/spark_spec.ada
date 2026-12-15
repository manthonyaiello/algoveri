with Interfaces;
with SPARK.Big_Integers; use SPARK.Big_Integers;
with SPARK.Containers.Formal.Unbounded_Vectors;
with SPARK.Containers.Functional.Vectors;

package Ac_Automata with SPARK_Mode is
   --  All occurrences of every byte pattern in a byte text.

   --  The search function and the completeness lemma always terminate.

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
   package Pattern_Vectors is new SPARK.Containers.Formal.Unbounded_Vectors
     (Index_Type => Positive, Element_Type => Byte_Vectors.Vector,
      "=" => Byte_Vectors."=");
   --  One-based storage of patterns with zero-based pattern identifiers.
   type Match is record
      Pid : Usize;
      --  Zero-based pattern identifier.
      Idx : Usize;
      --  Zero-based start offset in the text.
   end record;
   --  A matching pattern and its start offset.
   type Result_Count is range 0 .. 2 ** 64 - 1;
   --  The full unsigned 64-bit vector length domain.
   subtype Result_Index is Result_Count range 1 .. Result_Count'Last;
   --  One-based storage indices over the full machine length domain.
   package Results is new SPARK.Containers.Functional.Vectors
     (Index_Type => Result_Index, Element_Type => Match,
      Use_Logical_Equality => True);
   --  SPARKlib result vectors with 64-bit storage indices.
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
   function Ac_Automata_Search
     (Haystack : Byte_Vectors.Vector; Patterns : Pattern_Vectors.Vector)
      return Results.Sequence
     with Pre => Byte_Vectors.Last_Index (Haystack) < 1_000_000
         and then Pattern_Vectors.Last_Index (Patterns) in 1 .. 999_999
         and then
           (for all P in 1 .. Pattern_Vectors.Last_Index (Patterns) =>
              Byte_Vectors.Last_Index (Pattern_Vectors.Element (Patterns, P))
                < 1_000_000),
       Post =>
         (for all K in 1 .. Results.Last (Ac_Automata_Search'Result) =>
            Results.Get (Ac_Automata_Search'Result, K).Pid
              < Usize (Pattern_Vectors.Last_Index (Patterns))
            and then Matches_At
              (Haystack,
               Pattern_Vectors.Element
                 (Patterns,
                  Natural (Results.Get (Ac_Automata_Search'Result, K).Pid) +
                    1),
               Sizes.To_Big_Integer
                 (Results.Get (Ac_Automata_Search'Result, K).Idx)));
   --  Return matching (pattern identifier, start offset) pairs.
   --  Lemma_Complete states that every valid occurrence is returned.
   --  @param Haystack Text bytes in their original order.
   --  @param Patterns Patterns in zero-based identifier order.
   --  @return Pairs identifying every pattern occurrence, including
   --  overlapping matches.

   procedure Lemma_Complete
     (Haystack : Byte_Vectors.Vector; Patterns : Pattern_Vectors.Vector;
      Pid, I : Big_Integer)
     with Ghost, Always_Terminates,
       Pre => Byte_Vectors.Last_Index (Haystack) < 1_000_000
         and then Pattern_Vectors.Last_Index (Patterns) in 1 .. 999_999
         and then
           (for all P in 1 .. Pattern_Vectors.Last_Index (Patterns) =>
              Byte_Vectors.Last_Index (Pattern_Vectors.Element (Patterns, P))
                < 1_000_000)
         and then Pid >= 0
         and then Pid < To_Big_Integer (Pattern_Vectors.Last_Index (Patterns))
         and then Matches_At
           (Haystack, Pattern_Vectors.Element (Patterns, To_Integer (Pid) +
             1), I),
       Post =>
         (for some K in
            1 .. Results.Last (Ac_Automata_Search (Haystack, Patterns)) =>
            Sizes.To_Big_Integer
              (Results.Get (Ac_Automata_Search (Haystack, Patterns), K).Pid)
                = Pid
            and then Sizes.To_Big_Integer
              (Results.Get (Ac_Automata_Search (Haystack, Patterns), K).Idx)
                = I);
   --  Prove that the occurrence of pattern Pid at mathematical offset I
   --  belongs to the result, including empty and overlapping occurrences.
   --  @param Haystack Text bytes in their original order.
   --  @param Patterns Patterns in zero-based identifier order.
   --  @param Pid Zero-based pattern identifier.
   --  @param I Zero-based mathematical start offset of the occurrence.
   --  </spec>
end Ac_Automata;
package body Ac_Automata with SPARK_Mode is
   --  <code>
   function Ac_Automata_Search
     (Haystack : Byte_Vectors.Vector; Patterns : Pattern_Vectors.Vector)
      return Results.Sequence is
   begin
      raise Program_Error;
      return Results.Empty_Sequence;
   end Ac_Automata_Search;

   procedure Lemma_Complete
     (Haystack : Byte_Vectors.Vector; Patterns : Pattern_Vectors.Vector;
      Pid, I : Big_Integer) is
   begin
      raise Program_Error;
   end Lemma_Complete;
   --  </code>
end Ac_Automata;
