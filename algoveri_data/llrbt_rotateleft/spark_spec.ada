with Interfaces;
with SPARK.Big_Integers; use SPARK.Big_Integers;
with SPARK.Containers.Functional.Sets;

package Llrbt_Rotateleft with SPARK_Mode is
   --  Left rotation with color transfer in an owned red-black tree.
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
   --  Return S with Value included, preserving existing membership.
   type Node;
   --  A tree node completed by its owned children below.
   type Tree is access Node;
   --  An owned subtree; null represents None.
   type Node is record
      Val : U64;
      --  Value stored at this node.
      Is_Red : Boolean;
      --  Whether the link from the parent to this node is red.
      Left : Tree;
      --  Owned left subtree.
      Right : Tree;
      --  Owned right subtree.
   end record;
   --  A node whose child access values have SPARK ownership.
   function Values (T : access constant Node) return Sets.Set is
     (if T = null then Sets.Empty_Set
      else Include (Sets.Union (Values (T.Left), Values (T.Right)), T.Val))
     with Ghost => SPARKlib_Full, Subprogram_Variant => (Structural => T);
   --  Return the mathematical set of values in T; empty for null.
   function Is_Bst (T : access constant Node) return Boolean is
     (T = null or else
        ((for all X of Values (T.Left) => X < T.Val)
         and then Is_Bst (T.Left)
         and then (for all X of Values (T.Right) => X > T.Val)
         and then Is_Bst (T.Right)))
     with Ghost => SPARKlib_Full, Subprogram_Variant => (Structural => T);
   --  Return whether every subtree satisfies strict BST ordering.
   function Black_Height (T : access constant Node) return Big_Integer is
     (if T = null then 1
      elsif Black_Height (T.Left) /= -1
        and then Black_Height (T.Right) /= -1
        and then Black_Height (T.Left) = Black_Height (T.Right)
      then
        (if not T.Is_Red then Black_Height (T.Left) + 1
         else Black_Height (T.Left))
      else -1)
     with Ghost => SPARKlib_Full, Subprogram_Variant => (Structural => T);
   --  Return the number of black nodes on every path from T down to null,
   --  counting null as one, or -1 where two such paths differ.
   function Is_Red (T : access constant Node) return Boolean is
     (T /= null and then T.Is_Red)
     with Ghost => SPARKlib_Full;
   --  Return whether T is a red node; null is black.
   function Satisfies_Red_Props (T : access constant Node) return Boolean is
     (T = null or else
        (Satisfies_Red_Props (T.Left)
         and then Satisfies_Red_Props (T.Right)
         and then not Is_Red (T.Right)
         and then (if Is_Red (T.Left) then not Is_Red (T.Left.Left))))
     with Ghost => SPARKlib_Full, Subprogram_Variant => (Structural => T);
   --  Return whether no node of T has a red right child, or a red left
   --  child that itself has a red left child.
   function Is_Llrbt (T : access constant Node) return Boolean is
     (Is_Bst (T)
      and then Black_Height (T) /= -1
      and then Satisfies_Red_Props (T))
     with Ghost => SPARKlib_Full;
   --  Return whether T is a left-leaning red-black tree. The root may be
   --  red or black.
   --  </preamble>

   --  <helpers>
   --  </helpers>
   --  <proofs>
   --  </proofs>

   --  <spec>
   procedure Fixup_Rotate_Left (T : in out Tree)
     with Always_Terminates => False,
       Pre => T /= null and then Is_Bst (T)
         and then T.Right /= null and then T.Right.Is_Red,
       Post => T /= null
         and then Is_Bst (T)
         and then Values (T) = Values (T)'Old
         and then T.Left /= null
         and then Black_Height (T) = Black_Height (T)'Old
         and then T.Is_Red = T.Is_Red'Old
         and then T.Left.Is_Red;
   --  Rotate left, preserving values, ordering, black height and root color,
   --  with a red left child in the result.
   --  </spec>
end Llrbt_Rotateleft;

package body Llrbt_Rotateleft with SPARK_Mode is
   --  <code>
   procedure Fixup_Rotate_Left (T : in out Tree) is
   begin
      raise Program_Error;
   end Fixup_Rotate_Left;
   --  </code>
end Llrbt_Rotateleft;
