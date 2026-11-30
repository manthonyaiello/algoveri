with Interfaces;
with SPARK.Containers.Formal.Unbounded_Vectors;
with SPARK.Containers.Functional.Vectors;
with SPARK.Lemmas.Integer_Arithmetic;
with SPARK.Big_Integers; use SPARK.Big_Integers;

package Knapsack_01 with SPARK_Mode is
   --  The 0/1 knapsack optimum over machine-sized weights and values.

   --  <preamble>
   subtype U64 is Interfaces.Unsigned_64;
   --  The full Verus u64 range.
   use type U64;
   package Vectors is new SPARK.Containers.Formal.Unbounded_Vectors
     (Index_Type => Positive, Element_Type => U64);
   --  One-based SPARKlib vectors of weights and values.
   function Bounded (Items : Vectors.Vector) return Boolean is
     (Vectors.Last_Index (Items) <= 100
      and then (for all I in 1 .. Vectors.Last_Index (Items) =>
                  Vectors.Element (Items, I) <= 1000));
   --  Return whether Items satisfies the pilot's item bounds.
   subtype Item_Count is Natural range 0 .. 100;
   --  The original maximum number of items.
   type Selection_Id is range 0 .. 2 ** 100 - 1;
   --  Enumeration of every Boolean selection of at most one hundred items.
   package Selection_Numbers is new Signed_Conversions (Selection_Id);
   --  Mathematical interpretation of selection enumeration indices.
   function Last_Selection (N : Item_Count) return Selection_Id
     with Post => Selection_Numbers.To_Big_Integer (Last_Selection'Result)
       = To_Big_Integer (2) ** N - 1;
   --  Largest encoding of an N-item Boolean selection.
   package Selections is new SPARK.Containers.Functional.Vectors
     (Index_Type => Positive, Element_Type => Boolean,
      Use_Logical_Equality => True);
   --  SPARKlib Boolean sequences representing selected items.
   function Selection (Bits : Selection_Id; N : Item_Count)
     return Selections.Sequence is
     (if N = 0 then Selections.Empty_Sequence
      else Selections.Add (Selection (Bits / 2, N - 1), Bits mod 2 = 1))
     with Ghost, Pre => Bits <= Last_Selection (N),
       Post => Selections.Last (Selection'Result) = N,
       Subprogram_Variant => (Decreases => N);
   --  Decode an enumeration index into its N-item Boolean sequence.
   function Total
     (Bits : Selection_Id; Items : Vectors.Vector; N : Item_Count) return U64 is
     (if N = 0 then 0
      else Total (Bits / 2, Items, N - 1)
        + (if Selections.Get (Selection (Bits, N), N)
           then Vectors.Element (Items, N) else 0))
     with Ghost,
       Pre => Bounded (Items) and then N <= Vectors.Last_Index (Items)
         and then Bits <= Last_Selection (N),
       Post => Total'Result <= U64 (1000 * N),
       Subprogram_Variant => (Decreases => N);
   --  Sum the selected entries of Items in the first N positions.
   --  </preamble>

   --  <helpers>
   --  </helpers>
   --  <proofs>
   --  </proofs>

   --  <spec>
   procedure Solve
     (Weights, Values : Vectors.Vector; Capacity : U64; Result : out U64)
     with Always_Terminates => False,
       Pre => Bounded (Weights) and then Bounded (Values)
         and then Vectors.Last_Index (Weights) = Vectors.Last_Index (Values)
         and then Capacity <= 1000,
       Post =>
         (for all Bits in Selection_Id range
            0 .. Last_Selection (Vectors.Last_Index (Weights)) =>
              (if Total (Bits, Weights, Vectors.Last_Index (Weights)) <= Capacity
               then Total (Bits, Values, Vectors.Last_Index (Values)) <= Result))
         and then
         (for some Bits in Selection_Id range
            0 .. Last_Selection (Vectors.Last_Index (Weights)) =>
              Total (Bits, Weights, Vectors.Last_Index (Weights)) <= Capacity
              and then Total (Bits, Values, Vectors.Last_Index (Values)) = Result);
   --  Return the attainable upper bound on values of all feasible selections.
   --  </spec>
end Knapsack_01;

package body Knapsack_01 with SPARK_Mode is
   function Last_Selection (N : Item_Count) return Selection_Id is
      procedure Power_Constants
        with Ghost => Static,
          Post => To_Big_Integer (2) ** 100 = Selection_Numbers.To_Big_Integer (Selection_Id'Last) + 1;
      --  Establish the finite enumeration limit without executable proof work.
      procedure Power_Constants is
      begin
         pragma Assert (To_Big_Integer (2) ** 1 = Selection_Numbers.To_Big_Integer (2 ** 1 - 1) + 1);
         pragma Assert (To_Big_Integer (2) ** 2 = Selection_Numbers.To_Big_Integer (2 ** 2 - 1) + 1);
         pragma Assert (To_Big_Integer (2) ** 3 = Selection_Numbers.To_Big_Integer (2 ** 3 - 1) + 1);
         pragma Assert (To_Big_Integer (2) ** 4 = Selection_Numbers.To_Big_Integer (2 ** 4 - 1) + 1);
         pragma Assert (To_Big_Integer (2) ** 5 = Selection_Numbers.To_Big_Integer (2 ** 5 - 1) + 1);
         pragma Assert (To_Big_Integer (2) ** 6 = Selection_Numbers.To_Big_Integer (2 ** 6 - 1) + 1);
         pragma Assert (To_Big_Integer (2) ** 7 = Selection_Numbers.To_Big_Integer (2 ** 7 - 1) + 1);
         pragma Assert (To_Big_Integer (2) ** 8 = Selection_Numbers.To_Big_Integer (2 ** 8 - 1) + 1);
         pragma Assert (To_Big_Integer (2) ** 9 = Selection_Numbers.To_Big_Integer (2 ** 9 - 1) + 1);
         pragma Assert (To_Big_Integer (2) ** 10 = Selection_Numbers.To_Big_Integer (2 ** 10 - 1) + 1);
         pragma Assert (To_Big_Integer (2) ** 20 = Selection_Numbers.To_Big_Integer (2 ** 20 - 1) + 1);
         pragma Assert (To_Big_Integer (2) ** 30 = Selection_Numbers.To_Big_Integer (2 ** 30 - 1) + 1);
         pragma Assert (To_Big_Integer (2) ** 40 = Selection_Numbers.To_Big_Integer (2 ** 40 - 1) + 1);
         pragma Assert (To_Big_Integer (2) ** 50 = Selection_Numbers.To_Big_Integer (2 ** 50 - 1) + 1);
         pragma Assert (To_Big_Integer (2) ** 60 = Selection_Numbers.To_Big_Integer (2 ** 60 - 1) + 1);
         pragma Assert (To_Big_Integer (2) ** 70 = Selection_Numbers.To_Big_Integer (2 ** 70 - 1) + 1);
         pragma Assert (To_Big_Integer (2) ** 80 = Selection_Numbers.To_Big_Integer (2 ** 80 - 1) + 1);
         pragma Assert (To_Big_Integer (2) ** 90 = Selection_Numbers.To_Big_Integer (2 ** 90 - 1) + 1);
         pragma Assert (To_Big_Integer (2) ** 99 = Selection_Numbers.To_Big_Integer (2 ** 99 - 1) + 1);
         pragma Assert (To_Big_Integer (2) ** 100 = Selection_Numbers.To_Big_Integer (2 ** 100 - 1) + 1);
      end Power_Constants;
   begin
      Power_Constants;
      SPARK.Lemmas.Integer_Arithmetic.Lemma_Exp_Is_Monotonic_2 (2, 0, N);
      SPARK.Lemmas.Integer_Arithmetic.Lemma_Exp_Is_Monotonic_2 (2, N, 100);
      return Selection_Numbers.From_Big_Integer (To_Big_Integer (2) ** N - 1);
   end Last_Selection;

   --  <code>
   procedure Solve
     (Weights, Values : Vectors.Vector; Capacity : U64; Result : out U64) is
   begin
      raise Program_Error;
   end Solve;
   --  </code>
end Knapsack_01;
