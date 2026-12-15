with Interfaces;
with SPARK.Big_Integers; use SPARK.Big_Integers;
with SPARK.Containers.Functional.Sets;

package Lca with SPARK_Mode is
   --  Lowest common ancestor in an owned binary tree with distinct values.

   --  <preamble>
   subtype U64 is Interfaces.Unsigned_64;
   --  The full Verus u64 value range.
   use type U64;
   package Sets is new SPARK.Containers.Functional.Sets (Element_Type => U64);
   --  Mathematical sets of node values.
   function Include (S : Sets.Set; V : U64) return Sets.Set is
     (if Sets.Contains (S, V) then S else Sets.Add (S, V))
     with Ghost;
   --  Return S with V included.
   --  @param S Input set of stored values.
   --  @param V Value to include; existing membership is preserved.
   --  @return S with V present; repeated inclusion does not add a distinct
   --  member.
   type Node;
   --  A node completed by its owned child subtrees.
   type Tree is access Node;
   --  An owned subtree; null represents None.
   type Node is record
      Val : U64;
      --  Value identifying this node.
      Left : Tree;
      --  Owned left subtree.
      Right : Tree;
      --  Owned right subtree.
   end record;
   --  A binary tree node with ownership of its children.
   type Optional_Value (Present : Boolean := False) is record
      case Present is
         when True =>
            Value : U64;
            --  The returned node value.
         when False => null;
      end case;
   end record;
   --  An optional node value.
   --  @field Present True when Value is available.
   function Values (T : access constant Node) return Sets.Set is
     (if T = null then Sets.Empty_Set
      else Include (Sets.Union (Values (T.Left), Values (T.Right)), T.Val))
     with Ghost, Subprogram_Variant => (Structural => T);
   --  Return the set of all values in T.
   --  @param T Root of the subtree; null denotes an empty tree.
   --  @return Distinct values stored in T, or the empty set for null.
   function Contains (T : access constant Node; Target : U64) return Boolean is
     (T /= null and then
        (T.Val = Target or else Contains (T.Left, Target)
         or else Contains (T.Right, Target)))
     with Subprogram_Variant => (Structural => T);
   --  Return whether T contains Target.
   --  @param T Root of the subtree; null denotes an empty tree.
   --  @param Target Node value to locate; it may be absent.
   --  @return True when a node of T has value Target; False for null.
   function Distinct (T : access constant Node) return Boolean is
     (T = null or else
        (Distinct (T.Left) and then Distinct (T.Right)
         and then not Contains (T.Left, T.Val)
         and then not Contains (T.Right, T.Val)
         and then Sets.Is_Empty
           (Sets.Intersection (Values (T.Left), Values (T.Right)))))
     with Ghost, Subprogram_Variant => (Structural => T);
   --  Return whether every node value occurs exactly once.
   --  @param T Root of the subtree; null denotes an empty tree.
   --  @return True when every stored value occurs once; the empty tree
   --  satisfies it.
   function Get_Depth (T : access constant Node; Target : U64)
     return Big_Integer is
     (if T = null then -1
      elsif T.Val = Target then 0
      elsif Get_Depth (T.Left, Target) >= 0 then Get_Depth (T.Left, Target) + 1
      elsif Get_Depth (T.Right, Target) >= 0 then Get_Depth (T.Right, Target)
        + 1
      else -1)
     with Ghost, Subprogram_Variant => (Structural => T);
   --  Return Target's mathematical depth, or -1 for None.
   --  @param T Root of the subtree; null denotes an empty tree.
   --  @param Target Node value to locate; it may be absent.
   --  @return Number of edges from T to Target, or -1 when Target is absent.
   function Get_Subtree (T : access constant Node; Target : U64)
     return access constant Node is
     (if T = null or else T.Val = Target then T
      elsif Get_Subtree (T.Left, Target) /= null then Get_Subtree (T.Left,
        Target)
      else Get_Subtree (T.Right, Target))
     with Ghost, Subprogram_Variant => (Structural => T);
   --  Return the subtree rooted at Target. Left occurrences take precedence
   --  when values repeat.
   --  @param T Root of the subtree; null denotes an empty tree.
   --  @param Target Node value to locate; it may be absent.
   --  @return The subtree rooted at Target, or null when no node has that
   --  value.
   function Is_Common_Ancestor
     (T : access constant Node; Anc, P, Q : U64) return Boolean is
     (Contains (Get_Subtree (T, Anc), P)
      and then Contains (Get_Subtree (T, Anc), Q))
     with Ghost;
   --  Return whether the subtree rooted at Anc contains both P and Q.
   --  @param T Root of the subtree; null denotes an empty tree.
   --  @param Anc Value identifying the proposed ancestor node.
   --  @param P First descendant value, which may equal the ancestor.
   --  @param Q Second descendant value, which may equal P or the ancestor.
   --  @return True when the subtree at Anc contains both P and Q.
   --  </preamble>

   --  <helpers>
   --  </helpers>
   --  <proofs>
   --  </proofs>

   --  <spec>
   function Lowest_Common_Ancestor
     (Root : access constant Node; P, Q : U64) return Optional_Value
     with Pre => Contains (Root, P) and then Contains (Root, Q)
         and then Distinct (Root),
       Post => Lowest_Common_Ancestor'Result.Present
         and then Is_Common_Ancestor
           (Root, Lowest_Common_Ancestor'Result.Value, P, Q)
         and then
           (for all X of Sets.Iterate (Values (Root)) =>
              (if Is_Common_Ancestor (Root, X, P, Q) then
                 Get_Depth (Root, X)
                   <= Get_Depth (Root, Lowest_Common_Ancestor'Result.Value)));
   --  Return a common ancestor at least as deep as every common ancestor.
   --  @param Root Read-only root with distinct node values and containing P
   --  and Q.
   --  @param P First descendant value, which may equal the ancestor.
   --  @param Q Second descendant value, which may equal P or the ancestor.
   --  @return A present node value of greatest depth among the common
   --  ancestors.
   --  </spec>
end Lca;

package body Lca with SPARK_Mode is
   --  <code>
   function Lowest_Common_Ancestor
     (Root : access constant Node; P, Q : U64) return Optional_Value is
   begin
      raise Program_Error;
      return (Present => False);
   end Lowest_Common_Ancestor;
   --  </code>
end Lca;
