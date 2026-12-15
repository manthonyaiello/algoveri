with Ada.Unchecked_Deallocation;
with Interfaces;
with SPARK.Big_Integers; use SPARK.Big_Integers;
with SPARK.Containers.Functional.Infinite_Sequences;
with SPARK.Containers.Functional.Sets;

package Ternarysearchtree_Delete with SPARK_Mode is
   --  Deletion and eager pruning in an owned ternary search tree.
   pragma Unevaluated_Use_Of_Old (Allow);

   --  <preamble>
   subtype Byte is Interfaces.Unsigned_8;
   --  A character in the full Verus u8 range.
   use type Byte;
   package Keys is new SPARK.Containers.Functional.Infinite_Sequences
     (Element_Type => Byte, Use_Logical_Equality => True);
   --  Unbounded byte sequences with one-based mathematical indices.
   use type Keys.Sequence;
   package Sets is new SPARK.Containers.Functional.Sets
     (Element_Type => Keys.Sequence, Equivalent_Elements => Keys."=",
      Enable_Handling_Of_Equivalence => False);
   --  Mathematical sets of byte sequences.
   use type Sets.Set;
   package Bytes is new SPARK.Containers.Functional.Sets (Element_Type =>
     Byte);
   --  Finite sets of first characters.

   function Include (S : Sets.Set; K : Keys.Sequence) return Sets.Set is
     (if Sets.Contains (S, K) then S else Sets.Add (S, K))
     with Ghost => SPARKlib_Full;
   --  Return S with K included.
   --  @param S Finite set before the operation; existing members retain their
   --  values.
   --  @param K Byte-sequence key; existing membership is preserved by Include.
   --  @return S with K present, retaining every other key.
   function Include_Byte (S : Bytes.Set; C : Byte) return Bytes.Set is
     (if Bytes.Contains (S, C) then S else Bytes.Add (S, C))
     with Ghost => SPARKlib_Full;
   --  Return S with C included.
   --  @param S Finite set before the operation; existing members retain their
   --  values.
   --  @param C Byte prepended to keys or included as a first character.
   --  @return S with C present, retaining every other byte.
   function Prefix (S : Sets.Set; C : Byte) return Sets.Set is
     (if Sets.Is_Empty (S) then Sets.Empty_Set
      else Include
        (Prefix (Sets.Remove (S, Sets.Choose (S)), C),
         Keys.Add (Sets.Choose (S), 1, C)))
     with Ghost => SPARKlib_Full,
       Subprogram_Variant => (Decreases => Sets.Length (S));
   --  Return the image of S under prepending C.
   --  @param S Finite set before the operation; existing members retain their
   --  values.
   --  @param C Byte prepended to keys or included as a first character.
   --  @return Exactly the keys C followed by K for each K in S.
   type Node;
   --  A node completed by its owned children.
   type Tree is access Node;
   --  An owned optional subtree; null represents None.
   type Node is record
      Val : Byte;
      --  Character at this node.
      Is_End : Boolean;
      --  Whether a key ends at this node.
      Left : Tree;
      --  Alternatives with smaller first characters.
      Mid : Tree;
      --  Suffixes following this character.
      Right : Tree;
      --  Alternatives with larger first characters.
   end record;
   --  A ternary search tree node with owned children.
   function Is_Empty (T : access constant Node) return Boolean is
     (T /= null and then not T.Is_End and then T.Left = null
      and then T.Mid = null and then T.Right = null);
   --  Return whether a present node has no terminal marker or children.
   --  @param T Root of the subtree; null denotes an empty tree.
   --  @return True for a present node with no terminal marker or children;
   --  False for null.
   function Contains (T : access constant Node; K : Keys.Sequence)
     return Boolean is
     (T /= null and then Keys.Length (K) > 0 and then
        (if Keys.Get (K, 1) < T.Val then Contains (T.Left, K)
         elsif Keys.Get (K, 1) > T.Val then Contains (T.Right, K)
         elsif Keys.Length (K) = 1 then T.Is_End
         else Contains (T.Mid, Keys.Remove (K, 1))))
     with Ghost => SPARKlib_Full, Subprogram_Variant => (Structural => T);
   --  Test represented key membership; null and an empty key give False.
   --  @param T Root of the subtree; null denotes an empty tree.
   --  @param K Byte-sequence key; existing membership is preserved by Include.
   --  @return True for a represented nonempty key; False for null or an empty
   --  key.
   function Has_Key (T : access constant Node) return Boolean is
     (T /= null and then
        (T.Is_End or else Has_Key (T.Left) or else Has_Key (T.Mid)
         or else Has_Key (T.Right)))
     with Ghost => SPARKlib_Full, Subprogram_Variant => (Structural => T);
   --  Return whether some terminal marker occurs in T.
   --  @param T Root of the subtree; null denotes an empty tree.
   --  @return True when some node carries a terminal marker; False for null.
   function Heads (T : access constant Node) return Bytes.Set is
     (if T = null then Bytes.Empty_Set
      elsif T.Is_End or else Has_Key (T.Mid) then
         Include_Byte (Bytes.Union (Heads (T.Left), Heads (T.Right)), T.Val)
      else Bytes.Union (Heads (T.Left), Heads (T.Right)))
     with Ghost => SPARKlib_Full, Subprogram_Variant => (Structural => T);
   --  Return the first characters of the keys represented by T.
   --  @param T Root of the subtree; null denotes an empty tree.
   --  @return Distinct first bytes of represented keys, or the empty set for
   --  null.
   function View (T : access constant Node) return Sets.Set is
     (if T = null then Sets.Empty_Set
      elsif T.Is_End then
         Include
           (Sets.Union
              (Sets.Union (View (T.Left), View (T.Right)),
               Prefix (View (T.Mid), T.Val)),
            Keys.Add (Keys.Empty_Sequence, T.Val))
      else Sets.Union
        (Sets.Union (View (T.Left), View (T.Right)),
         Prefix (View (T.Mid), T.Val)))
     with Ghost => SPARKlib_Full, Subprogram_Variant => (Structural => T);
   --  Return the represented key set, with the empty set for null.
   --  @param T Root of the subtree; null denotes an empty tree.
   --  @return Represented nonempty byte keys, or the empty set for null.
   function Well_Formed (T : access constant Node) return Boolean is
     (T = null or else
        (Well_Formed (T.Left) and then not Is_Empty (T.Left)
         and then (for all C of Heads (T.Left) => C < T.Val)
         and then Well_Formed (T.Right) and then not Is_Empty (T.Right)
         and then (for all C of Heads (T.Right) => C > T.Val)
         and then Well_Formed (T.Mid) and then not Is_Empty (T.Mid)))
     with Ghost => SPARKlib_Full, Subprogram_Variant => (Structural => T);
   --  Return recursive validity, pruning and strict branch ordering.
   --  @param T Root of the subtree; null denotes an empty tree.
   --  @return True for pruned children with strictly ordered alternative first
   --  bytes.
   function Optional_Well_Formed (T : access constant Node) return Boolean is
     (Well_Formed (T) and then not Is_Empty (T))
     with Ghost => SPARKlib_Full;
   --  Return whether T is absent or a valid nonempty node.
   --  @param T Root of the subtree; null denotes an empty tree.
   --  @return True for null or a well-formed node with at least one
   --  represented key.
   --  </preamble>

   --  <helpers>
   --  </helpers>
   --  <proofs>
   --  </proofs>

   --  <spec>
   procedure Delete (T : in out Tree; Key : Keys.Sequence)
     with Always_Terminates => True,
       Pre => Optional_Well_Formed (T),
       Post => Optional_Well_Formed (T)
         and then View (T) =
           (if Sets.Contains (View (T)'Old, Key)
            then Sets.Remove (View (T)'Old, Key) else View (T)'Old);
   --  Remove exactly Key and prune nodes that become empty.
   --  @param T Root of the subtree; null denotes an empty tree.
   --  @param Key Nonempty byte key to remove; absence preserves the
   --  represented key set.
   --  </spec>
end Ternarysearchtree_Delete;

package body Ternarysearchtree_Delete with SPARK_Mode is
   --  <code>
   procedure Delete (T : in out Tree; Key : Keys.Sequence) is
   begin
      raise Program_Error;
   end Delete;
   --  </code>
end Ternarysearchtree_Delete;
