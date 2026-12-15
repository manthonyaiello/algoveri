with Interfaces;
with SPARK.Containers.Functional.Sets;

package Bst_Zig with SPARK_Mode is
   --  A single right rotation of an owned binary search tree.
   pragma Unevaluated_Use_Of_Old (Allow);

   --  <preamble>
   subtype U64 is Interfaces.Unsigned_64;
   --  The full Verus u64 value range.
   use type U64;
   package Sets is new SPARK.Containers.Functional.Sets (Element_Type => U64);
   --  Mathematical sets of stored values.
   use type Sets.Set;
   function Include (S : Sets.Set; Value : U64) return Sets.Set is
     (if Sets.Contains (S, Value) then S else Sets.Add (S, Value));
   --  Return S with Value included.
   --  @param S Input set of stored values.
   --  @param Value Value to include; an existing member remains a single
   --  member.
   --  @return S with Value present, preserving every existing member.
   type Node;
   --  A node completed by its owned children below.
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
   --  A binary tree node with uniquely owned children.
   function Values (T : access constant Node) return Sets.Set is
     (if T = null then Sets.Empty_Set
      else Include (Sets.Union (Values (T.Left), Values (T.Right)), T.Val))
     with Subprogram_Variant => (Structural => T);
   --  Return the set of values in T.
   --  @param T Root of the subtree; null denotes an empty tree.
   --  @return Distinct values stored in T, or the empty set for null.
   function All_Less (T : access constant Node; Limit : U64) return Boolean is
     (T = null or else
        (T.Val < Limit and then All_Less (T.Left, Limit)
         and then All_Less (T.Right, Limit)))
     with Subprogram_Variant => (Structural => T);
   --  Return whether every stored value is strictly below Limit.
   --  @param T Root of the subtree; null denotes an empty tree.
   --  @param Limit Strict bound on the stored values.
   --  @return True when every value in T is strictly below Limit.
   function All_Greater (T : access constant Node; Limit : U64) return
     Boolean is
     (T = null or else
        (T.Val > Limit and then All_Greater (T.Left, Limit)
         and then All_Greater (T.Right, Limit)))
     with Subprogram_Variant => (Structural => T);
   --  Return whether every stored value is strictly above Limit.
   --  @param T Root of the subtree; null denotes an empty tree.
   --  @param Limit Strict bound on the stored values.
   --  @return True when every value in T is strictly above Limit.
   function Is_Bst (T : access constant Node) return Boolean is
     (T = null or else
        (All_Less (T.Left, T.Val) and then Is_Bst (T.Left)
         and then All_Greater (T.Right, T.Val) and then Is_Bst (T.Right)))
     with Subprogram_Variant => (Structural => T);
   --  Return whether every subtree satisfies strict BST ordering.
   --  @param T Root of the subtree; null denotes an empty tree.
   --  @return True when every subtree has strict search-tree ordering.
   --  </preamble>

   --  <helpers>
   --  </helpers>
   --  <proofs>
   --  </proofs>

   --  <spec>
   procedure Zig (T : in out Tree)
     with Always_Terminates,
       Pre => T /= null and then T.Left /= null and then Is_Bst (T),
       Post => T /= null and then Is_Bst (T)
         and then Values (T) = Values (T)'Old
         and then T.Val = T.Left.Val'Old
         and then T.Right /= null and then T.Right.Val = T.Val'Old;
   --  Rotate right, promoting the left child and retaining the old root on its
   --  right.
   --  @param T Owned root to update; it initially has the child structure
   --  required by Pre.
   --  </spec>
end Bst_Zig;
package body Bst_Zig with SPARK_Mode is
   --  <code>
   procedure Zig (T : in out Tree) is
   begin
      raise Program_Error;
   end Zig;
   --  </code>
end Bst_Zig;
