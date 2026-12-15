with Interfaces;
with SPARK.Containers.Functional.Sets;

package Splaytree_Splay with SPARK_Mode is
   --  Root access in an owned binary search tree.
   pragma Unevaluated_Use_Of_Old (Allow);

   --  <preamble>
   subtype U64 is Interfaces.Unsigned_64;
   --  The full Verus u64 element range.
   use type U64;
   package Sets is new SPARK.Containers.Functional.Sets (Element_Type => U64);
   --  Mathematical sets of stored values.
   use type Sets.Set;
   function Include (S : Sets.Set; Value : U64) return Sets.Set is
     (if Sets.Contains (S, Value) then S else Sets.Add (S, Value))
     with Ghost => SPARKlib_Full;
   --  Return S with Value included.
   --  @param S Input set of stored values.
   --  @param Value Key to promote when present; an absent key leaves some
   --  stored value at the root.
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
   procedure Splay (T : in out Tree; Value : U64)
     with Always_Terminates,
       Pre => T /= null and then Is_Bst (T),
       Post => T /= null
         and then Is_Bst (T)
         and then Values (T) = Values (T)'Old
         and then (if Sets.Contains (Values (T)'Old, Value) then T.Val = Value)
         and then (if not Sets.Contains (Values (T)'Old, Value)
                   then Sets.Contains (Values (T), T.Val));
   --  Preserve the nonempty BST and its values, moving Value to the root
   --  when present. Otherwise the root is a stored value.
   --  @param T Root of the subtree; null denotes an empty tree.
   --  @param Value Key to promote when present; an absent key leaves some
   --  stored value at the root.
   --  </spec>
end Splaytree_Splay;

package body Splaytree_Splay with SPARK_Mode is
   --  <code>
   procedure Splay (T : in out Tree; Value : U64) is
   begin
      raise Program_Error;
   end Splay;
   --  </code>
end Splaytree_Splay;
