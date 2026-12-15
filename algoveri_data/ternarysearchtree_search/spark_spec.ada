with Interfaces;
with SPARK.Big_Integers; use SPARK.Big_Integers;
with SPARK.Containers.Functional.Infinite_Sequences;
with SPARK.Containers.Functional.Sets;

package Ternarysearchtree_Search with SPARK_Mode is
   --  Membership in an owned ternary search tree of byte sequences.

   --  <preamble>
   subtype Byte is Interfaces.Unsigned_8;
   --  A character in the full u8 range.
   use type Byte;
   package Keys is new SPARK.Containers.Functional.Infinite_Sequences
     (Element_Type => Byte, Use_Logical_Equality => True);
   --  Unbounded byte sequences with one-based mathematical indices.
   package Bytes is new SPARK.Containers.Functional.Sets (Element_Type =>
     Byte);
   --  Sets of first characters represented by a subtree.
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
   --  @param T Optional node to test; null gives False.
   --  @return True for a present node without a terminal marker or children;
   --  False for null.
   function Contains (T : access constant Node; Key : Keys.Sequence)
     return Boolean is
     (T /= null and then Keys.Length (Key) > 0 and then
        (if Keys.Get (Key, 1) < T.Val then Contains (T.Left, Key)
         elsif Keys.Get (Key, 1) > T.Val then Contains (T.Right, Key)
         elsif Keys.Length (Key) = 1 then T.Is_End
         else Contains (T.Mid, Keys.Remove (Key, 1))))
     with Ghost, Subprogram_Variant => (Structural => T);
   --  Return the tree's key-lookup predicate; null and an empty key give
   --  False.
   --  @param T Optional subtree root; null gives False.
   --  @param Key Byte-sequence key to test; an empty key gives False.
   --  @return True when the key lookup reaches a matching terminal marker;
   --  False for null or an empty key.
   function Has_Key (T : access constant Node) return Boolean is
     (T /= null and then
        (T.Is_End or else Has_Key (T.Left) or else Has_Key (T.Mid)
         or else Has_Key (T.Right)))
     with Ghost, Subprogram_Variant => (Structural => T);
   --  Return whether a terminal marker occurs in T.
   --  @param T Optional subtree root; null gives False.
   --  @return True when some node carries a terminal marker; False for null.
   function Include_Byte (S : Bytes.Set; C : Byte) return Bytes.Set is
     (if Bytes.Contains (S, C) then S else Bytes.Add (S, C))
     with Ghost;
   --  Return S with C included.
   --  @param S Finite set of first bytes before C is included.
   --  @param C First byte whose membership is included in S.
   --  @return S with C present, retaining every other byte.
   function Heads (T : access constant Node) return Bytes.Set is
     (if T = null then Bytes.Empty_Set
      elsif T.Is_End or else Has_Key (T.Mid) then
         Include_Byte (Bytes.Union (Heads (T.Left), Heads (T.Right)), T.Val)
      else Bytes.Union (Heads (T.Left), Heads (T.Right)))
     with Ghost, Subprogram_Variant => (Structural => T);
   --  Return the first characters of represented keys.
   --  @param T Root of the subtree; null denotes an empty tree.
   --  @return Distinct first bytes of represented keys, or the empty set for
   --  null.
   function Well_Formed (T : access constant Node) return Boolean is
     (T = null or else
        (Well_Formed (T.Left) and then not Is_Empty (T.Left)
         and then (for all C in Byte =>
           (if Bytes.Contains (Heads (T.Left), C) then C < T.Val))
         and then Well_Formed (T.Right) and then not Is_Empty (T.Right)
         and then (for all C in Byte =>
           (if Bytes.Contains (Heads (T.Right), C) then C > T.Val))
         and then Well_Formed (T.Mid) and then not Is_Empty (T.Mid)))
     with Ghost, Subprogram_Variant => (Structural => T);
   --  Return recursive validity, pruning and strict branch ordering.
   --  @param T Root of the subtree; null denotes an empty tree.
   --  @return True for pruned children with strictly ordered alternative first
   --  bytes.
   function Optional_Well_Formed (T : access constant Node) return Boolean is
     (Well_Formed (T) and then not Is_Empty (T)) with Ghost;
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
   function Search (T : access constant Node; Key : Keys.Sequence) return
     Boolean
     with Pre => Optional_Well_Formed (T),
       Post => Search'Result = Contains (T, Key);
   --  Return whether Key belongs to the optional tree's view.
   --  @param T Root of the subtree; null denotes an empty tree.
   --  @param Key Byte key to test; an empty key must give False.
   --  @return True exactly when Key is represented; null and empty keys give
   --  False.
   --  </spec>
end Ternarysearchtree_Search;
package body Ternarysearchtree_Search with SPARK_Mode is
   --  <code>
   function Search (T : access constant Node; Key : Keys.Sequence) return
     Boolean is
   begin
      raise Program_Error;
      return False;
   end Search;
   --  </code>
end Ternarysearchtree_Search;
