with Interfaces;
with SPARK.Containers.Functional.Vectors;

package Unionfind_Find with SPARK_Mode is
   --  Representative lookup in a rank-ordered union-find forest.

   --  <preamble>
   subtype Usize is Interfaces.Unsigned_64;
   --  Unsigned 64-bit machine indices and ranks, matching Verus usize.
   use type Usize;
   type Index is range 1 .. 2 ** 64 - 1;
   --  One-based storage indices spanning every possible usize vector length.
   package Vectors is new SPARK.Containers.Functional.Vectors
     (Index_Type => Index, Element_Type => Usize, Use_Logical_Equality =>
       True);
   --  One-based storage for the zero-based parent and rank vectors.
   use type Vectors.Sequence;
   type Union_Find is record
      Parent : Vectors.Sequence;
      --  Zero-based parent of each node.
      Rank : Vectors.Sequence;
      --  Rank of each node.
   end record;
   --  A forest represented by parent and rank vectors.
   function Is_Valid (UF : Union_Find) return Boolean is
     (Vectors.Last (UF.Parent) = Vectors.Last (UF.Rank)
      and then
        (for all J in 1 .. Vectors.Last (UF.Parent) =>
           Vectors.Get (UF.Parent, J) < Usize (Vectors.Last (UF.Parent))
           and then Vectors.Get (UF.Rank, J) < Usize (Vectors.Last (UF.Parent))
           and then
             (if Vectors.Get (UF.Parent, J) /= Usize (J - 1) then
                Vectors.Get (UF.Rank, J)
                  < Vectors.Get
                      (UF.Rank, Index'Base (Vectors.Get (UF.Parent, J)) +
                        1))));
   --  Return whether lengths and bounds agree and nonroot edges increase rank.
   --  @param UF One-based parent and rank vectors representing zero-based
   --  nodes.
   --  @return True for equal vector lengths, in-range parents and bounded
   --  strictly increasing ranks on nonroot edges.
   function Measure (UF : Union_Find; I : Usize) return Usize is
     (if I < Usize (Vectors.Last (UF.Rank))
        and then Vectors.Get (UF.Rank, Index'Base (I) + 1)
          < Usize (Vectors.Last (UF.Parent))
      then Usize (Vectors.Last (UF.Parent))
        - Vectors.Get (UF.Rank, Index'Base (I) + 1)
      else 0)
     with Ghost;
   --  Measure the remaining rank range at I.
   --  @param UF One-based parent and rank vectors representing zero-based
   --  nodes.
   --  @param I Zero-based starting node; the model returns an invalid starting
   --  index unchanged.
   --  @return Parent-vector length minus the rank at I, or zero when the index
   --  or rank is out of range.
   function Spec_Find (UF : Union_Find; I : Usize) return Usize is
     (if I < Usize (Vectors.Last (UF.Parent))
        and then I < Usize (Vectors.Last (UF.Rank))
        and then Vectors.Get (UF.Rank, Index'Base (I) + 1)
          < Usize (Vectors.Last (UF.Parent))
      then
        (declare P : constant Usize := Vectors.Get (UF.Parent, Index'Base (I)
          + 1);
         --  Parent selected by the model's outer guards.
         begin
           (if P /= I and then P < Usize (Vectors.Last (UF.Rank))
              and then Vectors.Get (UF.Rank, Index'Base (P) + 1)
                < Usize (Vectors.Last (UF.Parent))
              and then Vectors.Get (UF.Rank, Index'Base (I) + 1)
                < Vectors.Get (UF.Rank, Index'Base (P) + 1)
            then Spec_Find (UF, P)
            else I))
      else I)
     with Ghost,
       Subprogram_Variant => (Decreases => Measure (UF, I));
   --  Return the root under the model's guarded parent relation.
   --  @param UF One-based parent and rank vectors representing zero-based
   --  nodes.
   --  @param I Zero-based starting node; the model returns an invalid starting
   --  index unchanged.
   --  @return Last node under the model's guarded, strictly increasing-rank
   --  parent relation.
   --  </preamble>

   --  <helpers>
   --  </helpers>
   --  <proofs>
   --  </proofs>

   --  <spec>
   procedure Find (UF : in out Union_Find; I : Usize; Root : out Usize)
     with Always_Terminates,
       Pre => Is_Valid (UF)
         and then I < Usize (Vectors.Last (UF.Parent)),
       Post => Is_Valid (UF)
         and then Root = Spec_Find (UF, I)
         and then
           (for all J in 1 .. Vectors.Last (UF.Parent) =>
              Spec_Find (UF, Usize (J - 1)) = Spec_Find (UF'Old, Usize (J -
                1)))
         and then Vectors.Last (UF.Parent) = Vectors.Last (UF'Old.Parent)
         and then UF.Rank = UF'Old.Rank;
   --  Return the representative in Root, keeping UF valid and every set and
   --  rank.
   --  @param UF One-based parent and rank vectors representing zero-based
   --  nodes.
   --  @param I Zero-based starting node; the model returns an invalid starting
   --  index unchanged.
   --  @param Root Zero-based representative of I, preserved by any permitted
   --  parent changes.
   --  </spec>
end Unionfind_Find;

package body Unionfind_Find with SPARK_Mode is
   --  <code>
   procedure Find (UF : in out Union_Find; I : Usize; Root : out Usize) is
   begin
      raise Program_Error;
   end Find;
   --  </code>
end Unionfind_Find;
