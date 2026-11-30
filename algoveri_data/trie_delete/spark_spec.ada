with Ada.Unchecked_Deallocation;
with Interfaces;
with SPARK.Big_Integers; use SPARK.Big_Integers;
with SPARK.Containers.Functional.Infinite_Sequences;
with SPARK.Containers.Functional.Sets;

package Trie_Delete with SPARK_Mode is
   --  Deletion and pruning in an owned byte trie.
   pragma Unevaluated_Use_Of_Old (Allow);

   --  <preamble>
   subtype Byte is Interfaces.Unsigned_8;
   --  The full Verus u8 alphabet.
   use type Byte;
   package Keys is new SPARK.Containers.Functional.Infinite_Sequences
     (Element_Type => Byte, Use_Logical_Equality => True);
   --  Unbounded byte sequences with one-based indices.
   use type Keys.Sequence;
   package Key_Sets is new SPARK.Containers.Functional.Sets
     (Element_Type => Keys.Sequence);
   --  Mathematical sets of byte sequences.
   use type Key_Sets.Set;
   type Node;
   --  A trie node completed by its owned children.
   type Tree is access Node;
   --  An owned optional subtree; null represents None.
   type Child_Array is array (Byte) of Tree;
   --  Exactly 256 owned child slots. The original well-formedness predicate
   --  fixes this length recursively; SPARKlib vectors reject owned accesses.
   type Node is record
      Is_End : Boolean;
      --  Whether the empty suffix is a stored key.
      Children : Child_Array;
      --  The owned child for each next byte.
   end record;
   --  One trie node with its terminal marker and children.
   function Is_Empty (T : access constant Node) return Boolean is
     (T = null or else
        (not T.Is_End and then
           (for all I in Byte => T.Children (I) = null)));
   --  Return whether T has neither a terminal marker nor a child.
   function Well_Formed (T : access constant Node) return Boolean is
     (T = null or else
        (for all I in Byte =>
           Well_Formed (T.Children (I))
           and then not (T.Children (I) /= null
                         and then Is_Empty (T.Children (I)))))
     with Subprogram_Variant => (Structural => T);
   --  Return whether every child is recursively valid and nonempty.
   function Opt_Well_Formed (T : access constant Node) return Boolean is
     (T = null or else (Well_Formed (T) and then not Is_Empty (T)));
   --  Return whether T is absent or recursively valid and nonempty.
   function Contains
     (T : access constant Node; Key : Keys.Sequence) return Boolean is
     (T /= null and then
        (if Keys.Length (Key) = 0 then T.Is_End
         else Contains (T.Children (Keys.Get (Key, 1)), Keys.Remove (Key, 1))))
     with Subprogram_Variant => (Decreases => Keys.Length (Key));
   --  Return whether following Key reaches a terminal marker in T.
   function Prefix (S : Key_Sets.Set; B : Byte) return Key_Sets.Set is
     (if Key_Sets.Is_Empty (S) then Key_Sets.Empty_Set
      else Key_Sets.Union
        (Prefix (Key_Sets.Remove (S, Key_Sets.Choose (S)), B),
         Key_Sets.Add (Key_Sets.Empty_Set,
                       Keys.Add (Key_Sets.Choose (S), 1, B))))
     with Ghost => SPARKlib_Full,
       Subprogram_Variant => (Decreases => Key_Sets.Length (S));
   --  Return the image of S under prepending B to every key.
   type Key_Set_Array is array (Byte) of Key_Sets.Set;
   --  The sets of keys contributed by each child.
   function Union_First (S : Key_Set_Array; Count : Natural)
     return Key_Sets.Set is
     (if Count = 0 then Key_Sets.Empty_Set
      else Key_Sets.Union (Union_First (S, Count - 1), S (Byte (Count - 1))))
     with Ghost => SPARKlib_Full, Pre => Count <= 256,
       Subprogram_Variant => (Decreases => Count);
   --  Return the union of the first Count sets in byte order.
   function View (T : access constant Node) return Key_Sets.Set
     with Ghost => SPARKlib_Full, Subprogram_Variant => (Structural => T);
   --  Return the set of keys stored in T; empty for an absent subtree.
   function Child_Views (Children : Child_Array) return Key_Set_Array is
     (Key_Set_Array'(for I in Byte => Prefix (View (Children (I)), I)))
     with Ghost => SPARKlib_Full, Subprogram_Variant => (Structural => Children);
   --  Return each child's view with its byte prepended.
   function View (T : access constant Node) return Key_Sets.Set is
     (if T = null then Key_Sets.Empty_Set
      else Key_Sets.Union
        ((if T.Is_End then Key_Sets.Add (Key_Sets.Empty_Set, Keys.Empty_Sequence)
          else Key_Sets.Empty_Set), Union_First (Child_Views (T.Children), 256)));
   --  Return the set of keys stored in T; empty for an absent subtree.
   --  </preamble>

   --  <helpers>
   --  </helpers>
   --  <proofs>
   --  </proofs>

   --  <spec>
   procedure Delete (T : in out Tree; Key : Keys.Sequence)
     with Always_Terminates => False,
       Pre => Opt_Well_Formed (T),
       Post => Opt_Well_Formed (T)
         and then View (T) =
           (if Key_Sets.Contains (View (T)'Old, Key)
            then Key_Sets.Remove (View (T)'Old, Key) else View (T)'Old);
   --  Remove exactly Key and prune every empty node.
   --  </spec>
end Trie_Delete;

package body Trie_Delete with SPARK_Mode is
   --  <code>
   procedure Delete (T : in out Tree; Key : Keys.Sequence) is
   begin
      raise Program_Error;
   end Delete;
   --  </code>
end Trie_Delete;
