with Interfaces;
with SPARK.Containers.Functional.Sets;

package Bst_Search with SPARK_Mode is
   --  Membership search in an owned binary search tree.

   --  <preamble>
   subtype U64 is Interfaces.Unsigned_64;
   --  The full Verus u64 element range.
   use type U64;
   package Sets is new SPARK.Containers.Functional.Sets (Element_Type => U64);
   --  Mathematical sets of stored values.
   function Include (S : Sets.Set; Value : U64) return Sets.Set is
     (if Sets.Contains (S, Value) then S else Sets.Add (S, Value));
   --  Return S with Value included.
   type Node;
   --  A node completed by its owned children.
   type Tree is access Node;
   --  An owned optional subtree; null represents None.
   type Node is record
      Val : U64;
      --  Value stored at this node.
      Left : Tree;
      --  Owned left subtree.
      Right : Tree;
      --  Owned right subtree.
   end record;
   --  A tree node with independently owned children.
   function Values (T : access constant Node) return Sets.Set is
     (if T = null then Sets.Empty_Set
      else Include (Sets.Union (Values (T.Left), Values (T.Right)), T.Val))
     with Subprogram_Variant => (Structural => T);
   --  Return the mathematical set of values stored in T.
   function All_Less (T : access constant Node; Limit : U64) return Boolean is
     (T = null or else
        (T.Val < Limit and then All_Less (T.Left, Limit)
         and then All_Less (T.Right, Limit)))
     with Subprogram_Variant => (Structural => T);
   --  Return whether every stored value is strictly below Limit.
   function All_Greater (T : access constant Node; Limit : U64) return Boolean is
     (T = null or else
        (T.Val > Limit and then All_Greater (T.Left, Limit)
         and then All_Greater (T.Right, Limit)))
     with Subprogram_Variant => (Structural => T);
   --  Return whether every stored value is strictly above Limit.
   function Is_Bst (T : access constant Node) return Boolean is
     (T = null or else
        (All_Less (T.Left, T.Val) and then Is_Bst (T.Left)
         and then All_Greater (T.Right, T.Val) and then Is_Bst (T.Right)))
     with Subprogram_Variant => (Structural => T);
   --  Return whether every subtree satisfies strict BST ordering.
   --  </preamble>

   --  <helpers>
   --  </helpers>
   --  <proofs>
   --  </proofs>

   --  <spec>
   function Search (T : access constant Node; Value : U64) return Boolean
     with Pre => Is_Bst (T),
       Post => Search'Result = Sets.Contains (Values (T), Value);
   --  Return whether Value belongs to the tree's mathematical value set.
   --  </spec>
end Bst_Search;

package body Bst_Search with SPARK_Mode is
   --  <code>
   function Search (T : access constant Node; Value : U64) return Boolean is
   begin
      raise Program_Error;
      return False;
   end Search;
   --  </code>
end Bst_Search;

