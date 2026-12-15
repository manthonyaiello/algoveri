with Interfaces;
with SPARK.Big_Integers; use SPARK.Big_Integers;
with SPARK.Containers.Functional.Maps;

package Segmenttree_Modify with SPARK_Mode is
   --  Point updates on an owned segment tree of unsigned 64-bit values.
   pragma Unevaluated_Use_Of_Old (Allow);

   --  <preamble>
   subtype U64 is Interfaces.Unsigned_64;
   --  The full Verus u64 range for values and interval endpoints.
   use type U64;
   package Maps is new SPARK.Containers.Functional.Maps
     (Key_Type => U64, Element_Type => U64);
   --  Finite mathematical maps from leaf indices to their stored values.
   function Merge (Left, Right : Maps.Map) return Maps.Map is
     (if Maps.Is_Empty (Right) then Left
      elsif Maps.Has_Key (Left, Maps.Choose (Right)) then
         Merge (Left, Maps.Remove (Right, Maps.Choose (Right)))
      else Merge
        (Maps.Add (Left, Maps.Choose (Right),
                   Maps.Get (Right, Maps.Choose (Right))),
         Maps.Remove (Right, Maps.Choose (Right))))
     with Subprogram_Variant => (Decreases => Maps.Length (Right));
   --  Return the left-biased union used by the internal-node view.
   --  @param Left Map whose entries take precedence when both maps define a
   --  key.
   --  @param Right Map contributing keys absent from Left.
   --  @return Union of the two key sets, with Left's value for a shared key.
   type Node;
   --  A node completed by its owned children below.
   type Tree is access Node;
   --  An owned subtree; null represents None.
   type Node is record
      Val : U64;
      --  Maximum value stored in this node's interval.
      Low : U64;
      --  Inclusive lower endpoint.
      High : U64;
      --  Exclusive upper endpoint.
      Left : Tree;
      --  Owned left child.
      Right : Tree;
      --  Owned right child.
   end record;
   --  A segment-tree node with zero or two children when valid.
   function View (T : access constant Node) return Maps.Map is
     (if T = null then Maps.Empty_Map
      elsif T.Left = null and then T.Right = null then
         Maps.Add (Maps.Empty_Map, T.Low, T.Val)
      else Merge (View (T.Left), View (T.Right)))
     with Subprogram_Variant => (Structural => T);
   --  Return the recursive leaf map, preferring the left child on overlap.
   --  @param T Root of the subtree; null denotes an empty tree.
   --  @return Leaf-index map, with left-subtree entries taking precedence on
   --  overlap.
   function Is_Segment_Tree (T : access constant Node) return Boolean is
     (T /= null and then T.Low < T.High
      and then
        (if T.Left /= null and then T.Right /= null then
           T.Left.Low = T.Low
           and then T.Left.High = T.Low + (T.High - T.Low) / 2
           and then T.Right.Low = T.Low + (T.High - T.Low) / 2
           and then T.Right.High = T.High
           and then Is_Segment_Tree (T.Left)
           and then Is_Segment_Tree (T.Right)
           and then T.Val = U64'Max (T.Left.Val, T.Right.Val)
         else T.Left = null and then T.Right = null
           and then T.High - T.Low = 1)
      and then
        (for all K of Maps.Iterate (View (T)) =>
           K >= T.Low and then K < T.High)
      and then
        (for all K in U64 range T.Low .. T.High - 1 =>
           Maps.Has_Key (View (T), K))
      and then
        (for all K of Maps.Iterate (View (T)) =>
           Maps.Get (View (T), K) <= T.Val))
     with Ghost, Subprogram_Variant => (Structural => T);
   --  Return whether the ranges, children, maxima and leaf map agree.
   --  @param T Candidate subtree root; null makes the predicate False.
   --  @return True for a nonnull interval tree with consistent children and
   --  stored maxima.
   --  </preamble>

   --  <helpers>
   --  </helpers>
   --  <proofs>
   --  </proofs>

   --  <spec>
   procedure Modify (T : in out Tree; Index, Value : U64)
     with Always_Terminates,
       Pre => Is_Segment_Tree (T)
         and then T.Low <= Index and then Index < T.High,
       Post => Is_Segment_Tree (T)
         and then T.Low = T.Low'Old
         and then T.High = T.High'Old
         and then
           (for all K in U64 range T.Low'Old .. T.High'Old - 1 =>
              Maps.Get (View (T), K) =
                (if K = Index then Value else Maps.Get (View (T)'Old, K)));
   --  Replace the owned tree with a valid tree whose selected leaf is updated.
   --  @param T Owned nonnull valid segment tree containing Index in its
   --  interval.
   --  @param Index Leaf index in the tree's half-open interval.
   --  @param Value Replacement leaf value; all other leaf values are
   --  preserved.
   --  </spec>
end Segmenttree_Modify;

package body Segmenttree_Modify with SPARK_Mode is
   --  <code>
   procedure Modify (T : in out Tree; Index, Value : U64) is
   begin
      raise Program_Error;
   end Modify;
   --  </code>
end Segmenttree_Modify;
