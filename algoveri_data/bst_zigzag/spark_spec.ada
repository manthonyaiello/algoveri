with Interfaces;
with SPARK.Containers.Functional.Sets;

package Bst_Zigzag with SPARK_Mode is
   --  A left-right rotation of an owned binary search tree.
   pragma Unevaluated_Use_Of_Old (Allow);

   --  <preamble>
   subtype U64 is Interfaces.Unsigned_64;
   --  The full Verus u64 value range.
   use type U64;
   package Sets is new SPARK.Containers.Functional.Sets (Element_Type => U64);
   --  Mathematical sets of stored values.
   use type Sets.Set;
   function Include (S : Sets.Set; Value : U64) return Sets.Set is
     (if Sets.Contains (S, Value) then S else Sets.Add (S, Value))
     with Ghost => SPARKlib_Full;
   --  Return S with Value included.
   --  @param S Input set of stored values.
   --  @param Value Value to include; an existing member remains a single
   --  member.
   --  @return S with Value present, preserving every existing member.
   type Node;
   --  A tree node completed by its owned children below.
   type Tree is access Node;
   --  An owned subtree; null represents None.
   type Node is record
      Val : U64;
      --  Value stored at this node.
      Left : Tree;
      --  Owned left subtree.
      Right : Tree;
      --  Owned right subtree.
   end record;
   --  A node with uniquely owned children.
   function Values (T : access constant Node) return Sets.Set is
     (if T = null then Sets.Empty_Set
      else Include (Sets.Union (Values (T.Left), Values (T.Right)), T.Val))
     with Ghost => SPARKlib_Full, Subprogram_Variant => (Structural => T);
   --  Return the set of stored values; empty for null.
   --  @param T Root of the subtree; null denotes an empty tree.
   --  @return Distinct values stored in T, or the empty set for null.
   function Is_Bst (T : access constant Node) return Boolean is
     (T = null or else
        ((for all X of Values (T.Left) => X < T.Val)
         and then Is_Bst (T.Left)
         and then (for all X of Values (T.Right) => X > T.Val)
         and then Is_Bst (T.Right)))
     with Ghost => SPARKlib_Full, Subprogram_Variant => (Structural => T);
   --  Return whether every subtree satisfies strict BST ordering.
   --  @param T Root of the subtree; null denotes an empty tree.
   --  @return True when every subtree has strict search-tree ordering.
   --  </preamble>

   --  <helpers>
   --  </helpers>
   --  <proofs>
   --  </proofs>

   --  <spec>
   procedure Zig_Zag (T : in out Tree)
     with Always_Terminates,
       Pre => T /= null and then T.Left /= null
         and then T.Left.Right /= null and then Is_Bst (T),
       Post => T /= null
         and then Is_Bst (T)
         and then Values (T) = Values (T)'Old
         and then T.Val = T.Left.Right.Val'Old;
   --  Promote the left child's right child while preserving the BST and
   --  values.
   --  @param T Owned root to update; it initially has the child structure
   --  required by Pre.
   --  </spec>
end Bst_Zigzag;
package body Bst_Zigzag with SPARK_Mode is
   --  <code>
   procedure Zig_Zag (T : in out Tree) is
   begin
      raise Program_Error;
   end Zig_Zag;
   --  </code>
end Bst_Zigzag;
