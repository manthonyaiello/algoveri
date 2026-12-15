with Interfaces;
with SPARK.Big_Integers; use SPARK.Big_Integers;
with SPARK.Containers.Formal.Unbounded_Vectors;
with SPARK.Containers.Functional.Infinite_Sequences;

package Rod_Cutting with SPARK_Mode is
   --  Maximum revenue from pieces whose lengths sum to the rod length.

   --  <preamble>
   subtype U64 is Interfaces.Unsigned_64;
   --  The full Verus u64 price and result range.
   subtype Usize is Interfaces.Unsigned_64;
   --  The 64-bit machine rod-length type.
   use type U64;
   package Numbers is new Unsigned_Conversions (U64);
   --  Mathematical interpretation of unsigned machine integers.
   package Price_Vectors is new SPARK.Containers.Formal.Unbounded_Vectors
     (Index_Type => Positive, Element_Type => U64);
   --  One-based SPARKlib vectors of prices for successive piece lengths.
   package Cuts is new SPARK.Containers.Functional.Infinite_Sequences
     (Element_Type => Big_Integer, Use_Logical_Equality => True);
   --  Unbounded sequences of mathematical integer piece lengths.

   function Sum_Lengths (Pieces : Cuts.Sequence) return Big_Integer is
     (if Cuts.Length (Pieces) = 0 then 0
      else Cuts.Get (Pieces, 1) + Sum_Lengths (Cuts.Remove (Pieces, 1)))
     with Ghost,
       Subprogram_Variant => (Decreases => Cuts.Length (Pieces));
   --  Sum the mathematical piece lengths.
   --  @param Pieces Mathematical piece lengths; valid strategies require
   --  positive lengths.
   --  @return Total of the mathematical piece lengths, or zero for no pieces.

   function Get_Price
     (Prices : Price_Vectors.Vector; Index : Big_Integer) return Big_Integer is
     (if 0 <= Index and then Index < To_Big_Integer (Price_Vectors.Last_Index
       (Prices))
      then Numbers.To_Big_Integer
        (Price_Vectors.Element (Prices, To_Integer (Index + 1)))
      else 0)
     with Ghost;
   --  Return the price at a zero-based index, or zero outside the vector.
   --  @param Prices Price for length L is stored at one-based position L.
   --  @param Index Zero-based price index, so it denotes piece length Index +
   --  1.
   --  @return Price at Index + 1, or zero when Index is outside the price
   --  vector.

   function Calculate_Revenue
     (Pieces : Cuts.Sequence; Prices : Price_Vectors.Vector) return
       Big_Integer is
     (if Cuts.Length (Pieces) = 0 then 0
      else Get_Price (Prices, Cuts.Get (Pieces, 1) - 1)
        + Calculate_Revenue (Cuts.Remove (Pieces, 1), Prices))
     with Ghost,
       Subprogram_Variant => (Decreases => Cuts.Length (Pieces));
   --  Sum the prices associated with the piece lengths.
   --  @param Pieces Mathematical piece lengths; valid strategies require
   --  positive lengths.
   --  @param Prices Price for length L is stored at one-based position L.
   --  @return Total prices of all pieces; missing prices contribute zero.

   function Is_Valid_Strategy
     (Pieces : Cuts.Sequence; N : Big_Integer; Prices : Price_Vectors.Vector)
      return Boolean is
     ((for all I in Pieces => Cuts.Get (Pieces, I) > 0)
      and then
        (for all I in Pieces =>
           Cuts.Get (Pieces, I) - 1 < To_Big_Integer
             (Price_Vectors.Last_Index (Prices)))
      and then Sum_Lengths (Pieces) = N)
     with Ghost;
   --  Return whether positive, priced pieces have total length N.
   --  @param Pieces Mathematical piece lengths; valid strategies require
   --  positive lengths.
   --  @param N Required total piece length; zero admits the empty cutting
   --  strategy.
   --  @param Prices Price for length L is stored at one-based position L.
   --  @return True for positive priced pieces with total length exactly N.
   --  </preamble>

   --  <helpers>
   --  </helpers>
   --  <proofs>
   --  </proofs>

   --  <spec>
   function Rod_Cutting (N : Usize; Prices : Price_Vectors.Vector) return U64
     with Pre => N <= 1000
         and then Usize (Price_Vectors.Last_Index (Prices)) >= N
         and then
           (for all I in 1 .. Price_Vectors.Last_Index (Prices) =>
              Price_Vectors.Element (Prices, I) <= 10_000);
   --  Return the greatest revenue of a valid cutting strategy for N.
   --  Witness_Cuts and Lemma_Upper_Bound state attainability and optimality.
   --  @param N Required total piece length; zero admits the empty cutting
   --  strategy.
   --  @param Prices Price for length L is stored at one-based position L.
   --  @return Greatest revenue attained by pieces whose lengths sum to N.

   function Witness_Cuts
     (N : Usize; Prices : Price_Vectors.Vector) return Cuts.Sequence
     with Ghost,
       Pre => N <= 1000
         and then Usize (Price_Vectors.Last_Index (Prices)) >= N
         and then
           (for all I in 1 .. Price_Vectors.Last_Index (Prices) =>
              Price_Vectors.Element (Prices, I) <= 10_000),
       Post => Is_Valid_Strategy
           (Witness_Cuts'Result, Numbers.To_Big_Integer (N), Prices)
         and then Calculate_Revenue (Witness_Cuts'Result, Prices)
           = Numbers.To_Big_Integer (Rod_Cutting (N, Prices));
   --  Return a valid strategy that attains the reported maximum revenue.
   --  @param N Required total piece length; zero admits the empty cutting
   --  strategy.
   --  @param Prices Price for length L is stored at one-based position L.
   --  @return Positive priced pieces summing to N and attaining Rod_Cutting.

   procedure Lemma_Upper_Bound
     (N : Usize; Prices : Price_Vectors.Vector; Pieces : Cuts.Sequence)
     with Ghost, Always_Terminates,
       Pre => N <= 1000
         and then Usize (Price_Vectors.Last_Index (Prices)) >= N
         and then
           (for all I in 1 .. Price_Vectors.Last_Index (Prices) =>
              Price_Vectors.Element (Prices, I) <= 10_000)
         and then Is_Valid_Strategy (Pieces, Numbers.To_Big_Integer (N),
           Prices),
       Post => Calculate_Revenue (Pieces, Prices)
         <= Numbers.To_Big_Integer (Rod_Cutting (N, Prices));
   --  Prove that every valid strategy earns at most the reported revenue.
   --  @param N Required total piece length; zero admits the empty cutting
   --  strategy.
   --  @param Prices Price for length L is stored at one-based position L.
   --  @param Pieces Mathematical piece lengths; valid strategies require
   --  positive lengths.
   --  </spec>
end Rod_Cutting;

package body Rod_Cutting with SPARK_Mode is
   --  <code>
   function Rod_Cutting (N : Usize; Prices : Price_Vectors.Vector) return U64
     is
   begin
      raise Program_Error;
      return 0;
   end Rod_Cutting;

   function Witness_Cuts
     (N : Usize; Prices : Price_Vectors.Vector) return Cuts.Sequence is
   begin
      raise Program_Error;
      return Cuts.Empty_Sequence;
   end Witness_Cuts;

   procedure Lemma_Upper_Bound
     (N : Usize; Prices : Price_Vectors.Vector; Pieces : Cuts.Sequence) is
   begin
      raise Program_Error;
   end Lemma_Upper_Bound;
   --  </code>
end Rod_Cutting;
