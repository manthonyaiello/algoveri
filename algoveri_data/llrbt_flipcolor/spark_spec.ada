with Interfaces;
with SPARK.Big_Integers; use SPARK.Big_Integers;
with SPARK.Containers.Functional.Sets;

package Llrbt_Flipcolor with SPARK_Mode is
   --  Color flipping in an owned left-leaning red-black tree.
   pragma Unevaluated_Use_Of_Old (Allow);

   --  <preamble>
   subtype U64 is Interfaces.Unsigned_64;
   --  The full unsigned 64-bit element range.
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
   --  A node completed by its owned children below.
   type Tree is access Node;
   --  An owned subtree; null represents an absent child.
   type Node is record
      Val : U64;
      --  Value stored at this node.
      Is_Red : Boolean;
      --  Whether this node is red.
      Left : Tree;
      --  Owned left subtree.
      Right : Tree;
      --  Owned right subtree.
   end record;
   --  A node with separately owned children.
   function Values (T : access constant Node) return Sets.Set is
     (if T = null then Sets.Empty_Set
      else Include (Sets.Union (Values (T.Left), Values (T.Right)), T.Val))
     with Ghost => SPARKlib_Full, Subprogram_Variant => (Structural => T);
   --  Return the set of values in T, or the empty set for null.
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
   --  Return the common black height, counting null as one, or -1 if invalid.
   --  @param T Root of the subtree; null denotes an empty tree.
   --  @return Common black-node count including null, or -1 when root-to-null
   --  counts differ.
   function Is_Red (T : access constant Node) return Boolean is
     (T /= null and then T.Is_Red)
     with Ghost => SPARKlib_Full;
   --  Return whether T is red; null is black.
   --  @param T Optional node whose color is tested; null gives False.
   --  @return True for a nonnull red node; null has the black color.
   function Satisfies_Red_Props (T : access constant Node) return Boolean is
     (T = null or else
        (Satisfies_Red_Props (T.Left)
         and then Satisfies_Red_Props (T.Right)
         and then not Is_Red (T.Right)
         and then (if Is_Red (T.Left) then not Is_Red (T.Left.Left))))
     with Ghost => SPARKlib_Full, Subprogram_Variant => (Structural => T);
   --  Return whether no right child is red and no two left links in a row
   --  lead to red children, recursively throughout T.
   --  @param T Root of the subtree; null denotes an empty tree.
   --  @return True when red links have neither a right orientation nor
   --  consecutive left children.
   function Is_Llrbt (T : access constant Node) return Boolean is
     (Is_Bst (T)
      and then Black_Height (T) /= -1
      and then Satisfies_Red_Props (T))
     with Ghost => SPARKlib_Full;
   --  Return whether T is a left-leaning red-black tree with either root
   --  color.
   --  @param T Root of the subtree; null denotes an empty tree.
   --  @return True for strict ordering, equal black heights and the red-link
   --  restrictions.
   --  </preamble>

   --  <helpers>
   --  </helpers>
   --  <proofs>
   --  </proofs>

   --  <spec>
   procedure Flip_Colors (T : in out Tree)
     with Always_Terminates,
       Pre => T /= null and then T.Left /= null and then T.Right /= null
         and then T.Is_Red /= T.Left.Is_Red
         and then T.Left.Is_Red = T.Right.Is_Red
         and then Is_Bst (T),
       Post => T /= null
         and then Values (T) = Values (T)'Old
         and then Is_Bst (T)
         and then Black_Height (T) = Black_Height (T)'Old
         and then T.Left /= null
         and then T.Right /= null
         and then T.Is_Red /= T.Is_Red'Old
         and then T.Left.Is_Red /= T.Left.Is_Red'Old
         and then T.Right.Is_Red /= T.Right.Is_Red'Old;
   --  Toggle the root and its two children, preserving values, strict BST
   --  ordering and black height.
   --  @param T Owned nonnull BST root with two nonnull children, each of the
   --  opposite color to the root.
   --  </spec>
end Llrbt_Flipcolor;

package body Llrbt_Flipcolor with SPARK_Mode is
   --  <code>
   procedure Flip_Colors (T : in out Tree) is
   begin
      raise Program_Error;
   end Flip_Colors;
   --  </code>
end Llrbt_Flipcolor;
