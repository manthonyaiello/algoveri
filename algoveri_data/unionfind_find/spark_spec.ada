with Interfaces;
with SPARK.Containers.Functional.Vectors;

package Unionfind_Find with SPARK_Mode is
   --  Representative lookup in a rank-ordered union-find forest.

   --  Candidate acceptance requires a complete termination proof.
   --  Functions must terminate; every termination check must be proved.

   --  <preamble>
   subtype Usize is Interfaces.Unsigned_64;
   --  Unsigned 64-bit machine indices and ranks, matching Verus usize.
   use type Usize;
   type Index is range 1 .. 2 ** 64 - 1;
   --  One-based storage indices spanning every possible usize vector length.
   package Vectors is new SPARK.Containers.Functional.Vectors
     (Index_Type => Index, Element_Type => Usize, Use_Logical_Equality => True);
   --  One-based storage for the zero-based parent and rank vectors.
   use type Vectors.Sequence;
   type Union_Find is record
      Parent : Vectors.Sequence;
      --  Zero-based parent of each node.
      Rank : Vectors.Sequence;
      --  Rank of each node.
   end record;
   --  A forest represented by parent and rank vectors.
   type Find_Result is record
      Root : Usize;
      --  Representative returned by the lookup.
      Forest : Union_Find;
      --  Forest after the lookup.
   end record;
   --  The returned representative and updated union-find state.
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
                      (UF.Rank, Index'Base (Vectors.Get (UF.Parent, J)) + 1))));
   --  Return whether lengths and bounds agree and nonroot edges increase rank.
   function Measure (UF : Union_Find; I : Usize) return Usize is
     (if I < Usize (Vectors.Last (UF.Rank))
        and then Vectors.Get (UF.Rank, Index'Base (I) + 1)
          < Usize (Vectors.Last (UF.Parent))
      then Usize (Vectors.Last (UF.Parent))
        - Vectors.Get (UF.Rank, Index'Base (I) + 1)
      else 0)
     with Ghost;
   --  Return the remaining rank measure used by the abstract lookup.
   function Spec_Find (UF : Union_Find; I : Usize) return Usize is
     (if I < Usize (Vectors.Last (UF.Parent))
        and then I < Usize (Vectors.Last (UF.Rank))
        and then Vectors.Get (UF.Rank, Index'Base (I) + 1)
          < Usize (Vectors.Last (UF.Parent))
      then
        (declare P : constant Usize := Vectors.Get (UF.Parent, Index'Base (I) + 1);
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
   --  Follow precisely the guarded, increasing-rank edges of the Verus model.
   --  </preamble>

   --  <helpers>
   --  </helpers>
   --  <proofs>
   --  </proofs>

   --  <spec>
   function Find (UF : Union_Find; I : Usize) return Find_Result
     with Pre => Is_Valid (UF)
         and then I < Usize (Vectors.Last (UF.Parent)),
       Post => Is_Valid (Find'Result.Forest)
         and then Find'Result.Root = Spec_Find (Find'Result.Forest, I)
         and then
           (for all J in 1 .. Vectors.Last (Find'Result.Forest.Parent) =>
              Spec_Find (Find'Result.Forest, Usize (J - 1)) = Spec_Find (UF, Usize (J - 1)))
         and then Vectors.Last (Find'Result.Forest.Parent) = Vectors.Last (UF.Parent)
         and then Find'Result.Forest.Rank = UF.Rank;
   --  Return the representative and a valid forest preserving every set and rank.
   --  </spec>
end Unionfind_Find;

package body Unionfind_Find with SPARK_Mode is
   --  <code>
   function Find (UF : Union_Find; I : Usize) return Find_Result is
   begin
      raise Program_Error;
      return (Root => 0, Forest => UF);
   end Find;
   --  </code>
end Unionfind_Find;
