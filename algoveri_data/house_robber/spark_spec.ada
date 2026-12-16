with Interfaces;
with SPARK.Big_Integers; use SPARK.Big_Integers;
with SPARK.Containers.Formal.Unbounded_Vectors;
with SPARK.Containers.Functional.Infinite_Sequences;

package House_Robber with SPARK_Mode is
   --  Maximum loot from an increasing sequence of nonadjacent houses.

   --  <preamble>
   subtype U64 is Interfaces.Unsigned_64;
   --  House values and returned loot, as the Verus u64 type.
   use type U64;
   package Value_Numbers is new Unsigned_Conversions (U64);
   --  Mathematical interpretation of unsigned machine integers.
   package Vectors is new SPARK.Containers.Formal.Unbounded_Vectors
     (Index_Type => Positive, Element_Type => U64);
   --  One-based storage of the input house values.
   package Int_Seqs is new SPARK.Containers.Functional.Infinite_Sequences
     (Element_Type => Big_Integer, Use_Logical_Equality => True);
   --  Unbounded integer sequences with one-based positions.

   function Total_Loot
     (Houses, Nums : Int_Seqs.Sequence) return Big_Integer is
     (if Int_Seqs.Length (Houses) = 0 then 0
      else
        (if 0 <= Int_Seqs.Get (Houses, 1)
           and then Int_Seqs.Get (Houses, 1) < Int_Seqs.Length (Nums)
         then Int_Seqs.Get (Nums, Int_Seqs.Get (Houses, 1) + 1) else 0)
        + Total_Loot (Int_Seqs.Remove (Houses, 1), Nums))
     with Ghost,
       Subprogram_Variant => (Decreases => Int_Seqs.Length (Houses));
   --  Sum the values at the zero-based indices in Houses, counting an
   --  out-of-range index as zero.
   --  @param Houses Zero-based chosen house indices in visit order.
   --  @param Nums House values in their original order.
   --  @return Sum of the chosen house values, with zero for out-of-range
   --  indices.

   function Is_Valid_Robbery
     (Houses : Int_Seqs.Sequence; Nums_Len : Big_Integer) return Boolean is
     ((for all I in Houses =>
         0 <= Int_Seqs.Get (Houses, I)
         and then Int_Seqs.Get (Houses, I) < Nums_Len)
      and then
        (for all I in Houses =>
           (if I < Int_Seqs.Length (Houses) then
              Int_Seqs.Get (Houses, I + 1) >= Int_Seqs.Get (Houses, I) + 2)))
     with Ghost;
   --  Return whether Houses lists in-range indices in increasing order,
   --  with a gap of at least two between consecutive choices.
   --  @param Houses Zero-based chosen house indices in visit order.
   --  @param Nums_Len Exclusive upper bound on the candidate house indices.
   --  @return True for in-range increasing indices separated by at least two.

   function Prefix_To_Int
     (Nums : Vectors.Vector; Last : Natural) return Int_Seqs.Sequence is
     (if Last = 0 then Int_Seqs.Empty_Sequence
      else Int_Seqs.Add
        (Prefix_To_Int (Nums, Last - 1),
         Value_Numbers.To_Big_Integer (Vectors.Element (Nums, Last))))
     with Ghost,
       Pre => Last <= Vectors.Last_Index (Nums),
       Subprogram_Variant => (Decreases => Last);
   --  Return the first Last input values as mathematical integers.
   --  @param Nums House values in their original order.
   --  @param Last Number of leading elements to include.
   --  @return The first Last values as an integer sequence, or empty when Last
   --  is zero.

   function Seq_U64_To_Int (Nums : Vectors.Vector) return Int_Seqs.Sequence is
     (Prefix_To_Int (Nums, Vectors.Last_Index (Nums)))
     with Ghost;
   --  Return the input values as mathematical integers.
   --  @param Nums House values in their original order.
   --  @return House values converted exactly to mathematical integers in
   --  order.
   --  </preamble>

   --  <helpers>
   --  </helpers>
   --  <proofs>
   --  </proofs>

   --  <spec>
   function Rob (Nums : Vectors.Vector) return U64
     with Pre => Vectors.Last_Index (Nums) <= 100
       and then (for all I in 1 .. Vectors.Last_Index (Nums) =>
                   Vectors.Element (Nums, I) <= 10_000);
   --  Return the greatest attainable loot. Witness_Houses and
   --  Lemma_Upper_Bound state attainability and optimality.
   --  @param Nums House values in their original order.
   --  @return Greatest total value attainable from nonadjacent houses.

   function Witness_Houses (Nums : Vectors.Vector) return Int_Seqs.Sequence
     with Ghost,
       Pre => Vectors.Last_Index (Nums) <= 100
         and then (for all I in 1 .. Vectors.Last_Index (Nums) =>
                     Vectors.Element (Nums, I) <= 10_000),
       Post => Is_Valid_Robbery
           (Witness_Houses'Result, To_Big_Integer (Vectors.Last_Index (Nums)))
         and then Total_Loot (Witness_Houses'Result, Seq_U64_To_Int (Nums))
           = Value_Numbers.To_Big_Integer (Rob (Nums));
   --  Return a valid robbery plan whose loot equals the reported maximum.
   --  @param Nums House values in their original order.
   --  @return A valid selection of nonadjacent houses attaining Rob.

   procedure Lemma_Upper_Bound
     (Nums : Vectors.Vector; Houses : Int_Seqs.Sequence)
     with Ghost, Always_Terminates,
       Pre => Vectors.Last_Index (Nums) <= 100
         and then (for all I in 1 .. Vectors.Last_Index (Nums) =>
                     Vectors.Element (Nums, I) <= 10_000)
         and then Is_Valid_Robbery
           (Houses, To_Big_Integer (Vectors.Last_Index (Nums))),
       Post => Total_Loot (Houses, Seq_U64_To_Int (Nums))
         <= Value_Numbers.To_Big_Integer (Rob (Nums));
   --  Prove that every valid robbery plan has at most the reported loot.
   --  @param Nums House values in their original order.
   --  @param Houses Zero-based chosen house indices in visit order.
   --  </spec>
end House_Robber;
package body House_Robber with SPARK_Mode is
   --  <code>
   function Rob (Nums : Vectors.Vector) return U64 is
   begin
      raise Program_Error;
      return 0;
   end Rob;

   function Witness_Houses (Nums : Vectors.Vector) return Int_Seqs.Sequence is
   begin
      raise Program_Error;
      return Int_Seqs.Empty_Sequence;
   end Witness_Houses;

   procedure Lemma_Upper_Bound
     (Nums : Vectors.Vector; Houses : Int_Seqs.Sequence) is
   begin
      raise Program_Error;
   end Lemma_Upper_Bound;
   --  </code>
end House_Robber;
