with Interfaces;
with SPARK.Containers.Formal.Unbounded_Vectors;
with SPARK.Containers.Functional.Infinite_Sequences;
with SPARK.Big_Integers; use SPARK.Big_Integers;

package Jump_Game with SPARK_Mode is
   --  Reachability of the final index by strictly forward jumps.

   --  <preamble>
   subtype U64 is Interfaces.Unsigned_64;
   --  The full range of Verus u64 elements.
   use type U64;
   package Vectors is new SPARK.Containers.Formal.Unbounded_Vectors
     (Index_Type => Positive, Element_Type => U64);
   --  One-based storage for the input vector.
   package Numbers is new Unsigned_Conversions (U64);
   --  Mathematical interpretation of the input elements.
   package Paths is new SPARK.Containers.Functional.Infinite_Sequences
     (Element_Type => Big_Integer, Use_Logical_Equality => True);
   --  Unbounded sequences of mathematical, zero-based indices.
   function Is_Valid_Jump_Path
     (Path : Paths.Sequence; Nums : Vectors.Vector) return Boolean is
     (Paths.Length (Path) > 0
      and then Paths.Get (Path, 1) = 0
      and then Paths.Get (Path, Paths.Last (Path))
        = To_Big_Integer (Vectors.Last_Index (Nums)) - 1
      and then
        (for all I in Path =>
           Paths.Get (Path, I) >= 0
           and then Paths.Get (Path, I)
             < To_Big_Integer (Vectors.Last_Index (Nums)))
      and then
        (for all I in Path =>
           (if I < Paths.Last (Path) then
              Paths.Get (Path, I + 1) > Paths.Get (Path, I)
              and then Paths.Get (Path, I + 1) <= Paths.Get (Path, I)
                + Numbers.To_Big_Integer
                    (Vectors.Element
                       (Nums, To_Integer (Paths.Get (Path, I)) + 1)))))
     with Ghost;
   --  Return whether Path starts at zero, ends at the final input index,
   --  stays in bounds, and takes strictly forward jumps of allowed length.
   --  @param Path Candidate zero-based positions; the predicate checks their
   --  endpoints and jumps.
   --  @param Nums Maximum forward jump lengths at zero-based positions.
   --  @return True for an in-range path reaching the last position with
   --  permitted forward jumps.
   --  </preamble>

   --  <helpers>
   --  </helpers>
   --  <proofs>
   --  </proofs>

   --  <spec>
   function Can_Jump (Nums : Vectors.Vector) return Boolean
     with Pre => Vectors.Last_Index (Nums) in 1 .. 10_000
       and then (for all I in 1 .. Vectors.Last_Index (Nums) =>
                   Vectors.Element (Nums, I) <= 10_000);
   --  Return whether the final input index is reachable from zero.
   --  @param Nums Maximum forward jump lengths at zero-based positions.
   --  @return True exactly when a valid jump path reaches the final position.

   function Witness_Path (Nums : Vectors.Vector) return Paths.Sequence
     with Ghost,
       Pre => Vectors.Last_Index (Nums) in 1 .. 10_000
         and then (for all I in 1 .. Vectors.Last_Index (Nums) =>
                     Vectors.Element (Nums, I) <= 10_000)
         and then Can_Jump (Nums),
       Post => Is_Valid_Jump_Path (Witness_Path'Result, Nums);
   --  Return a valid jump path whenever Can_Jump reports reachability.
   --  @param Nums Maximum forward jump lengths at zero-based positions.
   --  @return A nonempty valid path from position zero to the final position.

   procedure Lemma_Reachable (Nums : Vectors.Vector; Path : Paths.Sequence)
     with Ghost,
       Always_Terminates,
       Pre => Vectors.Last_Index (Nums) in 1 .. 10_000
         and then (for all I in 1 .. Vectors.Last_Index (Nums) =>
                     Vectors.Element (Nums, I) <= 10_000)
         and then Is_Valid_Jump_Path (Path, Nums),
       Post => Can_Jump (Nums);
   --  Prove reachability from any valid jump path.
   --  @param Nums Maximum forward jump lengths at zero-based positions.
   --  @param Path Zero-based visited positions; the first position must be
   --  zero.
   --  </spec>
end Jump_Game;

package body Jump_Game with SPARK_Mode is
   --  <code>
   function Can_Jump (Nums : Vectors.Vector) return Boolean is
   begin
      raise Program_Error;
      return False;
   end Can_Jump;

   function Witness_Path (Nums : Vectors.Vector) return Paths.Sequence is
   begin
      raise Program_Error;
      return Paths.Empty_Sequence;
   end Witness_Path;

   procedure Lemma_Reachable (Nums : Vectors.Vector; Path : Paths.Sequence) is
   begin
      raise Program_Error;
   end Lemma_Reachable;
   --  </code>
end Jump_Game;
