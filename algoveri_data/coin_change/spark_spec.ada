with Interfaces;
with SPARK.Big_Integers; use SPARK.Big_Integers;
with SPARK.Containers.Formal.Unbounded_Vectors;
with SPARK.Containers.Functional.Infinite_Sequences;

package Coin_Change with SPARK_Mode is
   --  Fewest coins that make an amount, or -1 where no selection makes it.

   --  <preamble>
   subtype U64 is Interfaces.Unsigned_64;
   --  Coin values and the amount, as the Verus u64 type.
   subtype I64 is Interfaces.Integer_64;
   --  The returned coin count, as the Verus i64 type.
   use type U64, I64;
   package U64_Integers is new Unsigned_Conversions (U64);
   --  Mathematical interpretation of unsigned machine integers.
   package I64_Integers is new Signed_Conversions (I64);
   --  Mathematical interpretation of signed machine integers.
   package Coin_Vectors is new SPARK.Containers.Formal.Unbounded_Vectors
     (Index_Type => Positive, Element_Type => U64);
   --  One-based SPARKlib vectors of coin values.
   package Int_Seqs is new SPARK.Containers.Functional.Infinite_Sequences
     (Element_Type => Big_Integer, Use_Logical_Equality => True);
   --  Unbounded sequences of mathematical integers, indexed from one.

   function Total_Amount
     (Counts, Coins : Int_Seqs.Sequence) return Big_Integer is
     (if Int_Seqs.Length (Counts) = 0 then 0
      else Int_Seqs.Get (Counts, 1) * Int_Seqs.Get (Coins, 1)
        + Total_Amount (Int_Seqs.Remove (Counts, 1), Int_Seqs.Remove (Coins,
          1)))
     with Ghost,
       Pre => Int_Seqs.Length (Counts) = Int_Seqs.Length (Coins),
       Subprogram_Variant => (Decreases => Int_Seqs.Length (Counts));
   --  Return the monetary value of Counts: the sum of each count times the
   --  coin value at the same position.
   --  @param Counts Coin multiplicities in denomination order.
   --  @param Coins Coin denominations in their supplied order.
   --  @return Sum of each count multiplied by its corresponding denomination.
   function Total_Coins (Counts : Int_Seqs.Sequence) return Big_Integer is
     (if Int_Seqs.Length (Counts) = 0 then 0
      else Int_Seqs.Get (Counts, 1)
        + Total_Coins (Int_Seqs.Remove (Counts, 1)))
     with Ghost,
       Subprogram_Variant => (Decreases => Int_Seqs.Length (Counts));
   --  Return the number of coins used: the sum of Counts.
   --  @param Counts Coin multiplicities in denomination order.
   --  @return Sum of the multiplicities, or zero for an empty sequence.
   function Is_Valid_Change
     (Counts, Coins : Int_Seqs.Sequence; Amount : Big_Integer) return Boolean
       is
     (Int_Seqs.Length (Counts) = Int_Seqs.Length (Coins)
      and then (for all I in Counts => Int_Seqs.Get (Counts, I) >= 0)
      and then Total_Amount (Counts, Coins) = Amount)
     with Ghost;
   --  Return whether Counts holds one nonnegative count per coin type and
   --  its monetary value is Amount.
   --  @param Counts Coin multiplicities in denomination order.
   --  @param Coins Coin denominations in their supplied order.
   --  @param Amount Total monetary value to represent.
   --  @return True for one nonnegative count per denomination with total value
   --  Amount.
   function Prefix_To_Int
     (Coins : Coin_Vectors.Vector; Last : Natural) return Int_Seqs.Sequence is
     (if Last = 0 then Int_Seqs.Empty_Sequence
      else Int_Seqs.Add
             (Prefix_To_Int (Coins, Last - 1),
              U64_Integers.To_Big_Integer (Coin_Vectors.Element (Coins,
                Last))))
     with Ghost,
       Pre => Last <= Coin_Vectors.Last_Index (Coins),
       Subprogram_Variant => (Decreases => Last);
   --  Return the first Last coin values as mathematical integers.
   --  @param Coins Coin denominations in their supplied order.
   --  @param Last Number of leading elements to include.
   --  @return The first Last values as an integer sequence, or empty when Last
   --  is zero.
   function Seq_U64_To_Int
     (Coins : Coin_Vectors.Vector) return Int_Seqs.Sequence is
     (Prefix_To_Int (Coins, Coin_Vectors.Last_Index (Coins)))
     with Ghost;
   --  Return the coin values as a sequence of mathematical integers.
   --  @param Coins Coin denominations in their supplied order.
   --  @return The input values converted exactly to mathematical integers in
   --  order.
   --  </preamble>

   --  <helpers>
   --  </helpers>
   --  <proofs>
   --  </proofs>

   --  <spec>
   function Min_Coins (Coins : Coin_Vectors.Vector; Amount : U64) return I64
     with Pre => Coin_Vectors.Last_Index (Coins) in 1 .. 100
         and then Amount <= 10_000
         and then
           (for all I in 1 .. Coin_Vectors.Last_Index (Coins) =>
              Coin_Vectors.Element (Coins, I) in 1 .. 10_000);
   --  Return the fewest coins whose values sum to Amount, or -1 if no
   --  selection of coins does. Witness_Counts and Lemma_Lower_Bound state
   --  that property of the result.
   --  @param Coins Coin denominations in their supplied order.
   --  @param Amount Total monetary value to represent.
   --  @return Minimum coin count, or -1 when Amount cannot be represented.

   function Witness_Counts
     (Coins : Coin_Vectors.Vector; Amount : U64) return Int_Seqs.Sequence
     with Ghost,
       Pre => Coin_Vectors.Last_Index (Coins) in 1 .. 100
         and then Amount <= 10_000
         and then
           (for all I in 1 .. Coin_Vectors.Last_Index (Coins) =>
              Coin_Vectors.Element (Coins, I) in 1 .. 10_000)
         and then Min_Coins (Coins, Amount) /= -1,
       Post => Is_Valid_Change
           (Witness_Counts'Result, Seq_U64_To_Int (Coins),
            U64_Integers.To_Big_Integer (Amount))
         and then Total_Coins (Witness_Counts'Result)
           = I64_Integers.To_Big_Integer (Min_Coins (Coins, Amount));
   --  Return a valid change for Amount that uses exactly the reported
   --  number of coins: a result other than -1 is attained.
   --  @param Coins Coin denominations in their supplied order.
   --  @param Amount Total monetary value to represent.
   --  @return Nonnegative multiplicities attaining the reported minimum coin
   --  count.

   procedure Lemma_Lower_Bound
     (Coins : Coin_Vectors.Vector; Amount : U64; Counts : Int_Seqs.Sequence)
     with Ghost,
       Always_Terminates,
       Pre => Coin_Vectors.Last_Index (Coins) in 1 .. 100
         and then Amount <= 10_000
         and then
           (for all I in 1 .. Coin_Vectors.Last_Index (Coins) =>
              Coin_Vectors.Element (Coins, I) in 1 .. 10_000)
         and then Is_Valid_Change
           (Counts, Seq_U64_To_Int (Coins),
            U64_Integers.To_Big_Integer (Amount)),
       Post => Min_Coins (Coins, Amount) /= -1
         and then Total_Coins (Counts)
           >= I64_Integers.To_Big_Integer (Min_Coins (Coins, Amount));
   --  Prove that any valid change for Amount uses at least the reported
   --  number of coins, and that the result is not -1 when one exists: no
   --  change uses fewer coins, and a result of -1 means there is none.
   --  @param Coins Coin denominations in their supplied order.
   --  @param Amount Total monetary value to represent.
   --  @param Counts Coin multiplicities in denomination order.
   --  </spec>
end Coin_Change;

package body Coin_Change with SPARK_Mode is
   --  <code>
   function Min_Coins (Coins : Coin_Vectors.Vector; Amount : U64) return I64 is
   begin
      raise Program_Error;
      return -1;
   end Min_Coins;

   function Witness_Counts
     (Coins : Coin_Vectors.Vector; Amount : U64) return Int_Seqs.Sequence is
   begin
      raise Program_Error;
      return Int_Seqs.Empty_Sequence;
   end Witness_Counts;

   procedure Lemma_Lower_Bound
     (Coins : Coin_Vectors.Vector; Amount : U64; Counts : Int_Seqs.Sequence) is
   begin
      raise Program_Error;
   end Lemma_Lower_Bound;
   --  </code>
end Coin_Change;
