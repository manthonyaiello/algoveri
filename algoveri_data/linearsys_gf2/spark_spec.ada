with Interfaces;
with SPARK.Containers.Formal.Unbounded_Vectors;

package Linearsys_Gf2 with SPARK_Mode is
   --  Binary linear systems with at most one hundred rows and columns.

   --  <preamble>
   subtype U64 is Interfaces.Unsigned_64;
   --  The full Verus u64 element range.
   use type U64;
   package Vectors is new SPARK.Containers.Formal.Unbounded_Vectors
     (Index_Type => Positive, Element_Type => U64);
   --  One-based storage for binary machine-integer vectors.
   package Matrices is new SPARK.Containers.Formal.Unbounded_Vectors
     (Index_Type => Positive, Element_Type => Vectors.Vector,
      "=" => Vectors."=");
   --  A vector of row vectors.

   function Add_Gf2 (A, B : U64) return U64 is ((A + B) mod 2);
   --  Return the parity of the sum; reduction modulo 2 commutes with u64 wrap.
   function Mul_Gf2 (A, B : U64) return U64 is ((A * B) mod 2);
   --  Return the parity of the product; reduction modulo 2 commutes with u64 wrap.
   function Is_Binary_Vector (V : Vectors.Vector) return Boolean is
     (for all I in 1 .. Vectors.Last_Index (V) =>
        Vectors.Element (V, I) in 0 .. 1);
   --  Return whether every element of V is zero or one.
   function Is_Binary_Matrix
     (M : Matrices.Vector; Rows, Cols : Natural) return Boolean is
     (Matrices.Last_Index (M) = Rows
      and then (for all I in 1 .. Rows =>
        Vectors.Last_Index (Matrices.Element (M, I)) = Cols
        and then Is_Binary_Vector (Matrices.Element (M, I))));
   --  Return whether M has the given rectangular dimensions and binary entries.
   function Dot_Product_Gf2
     (Row, X : Vectors.Vector; K : Natural) return U64 is
     (if K = 0 then 0
      elsif K <= Vectors.Last_Index (Row)
        and then K <= Vectors.Last_Index (X)
      then Add_Gf2 (Mul_Gf2 (Vectors.Element (Row, K),
                            Vectors.Element (X, K)),
                    Dot_Product_Gf2 (Row, X, K - 1))
      else Dot_Product_Gf2 (Row, X, K - 1))
     with Subprogram_Variant => (Decreases => K);
   --  Return the prefix dot product modulo 2, skipping missing positions.
   function Is_Solution
     (A : Matrices.Vector; B, X : Vectors.Vector) return Boolean is
     (Matrices.Last_Index (A) = Vectors.Last_Index (B)
      and then Matrices.Last_Index (A) > 0
      and then Vectors.Last_Index (X) =
        Vectors.Last_Index (Matrices.Element (A, 1))
      and then Is_Binary_Vector (X)
      and then (for all I in 1 .. Matrices.Last_Index (A) =>
        Dot_Product_Gf2 (Matrices.Element (A, I), X,
                         Vectors.Last_Index (X)) = Vectors.Element (B, I)));
   --  Return whether the binary vector X satisfies every equation A * X = B.

   type Optional_Vector (Present : Boolean := False) is record
      case Present is
         when True =>
            Value : Vectors.Vector;
            --  The satisfying binary assignment.
         when False => null;
      end case;
   end record;
   --  Some(binary vector) or None.
   --  </preamble>

   --  <helpers>
   --  </helpers>
   --  <proofs>
   --  </proofs>

   --  <spec>
   function Solve_Linear_System_Gf2
     (Matrix : Matrices.Vector; B : Vectors.Vector) return Optional_Vector
     with Pre => Matrices.Last_Index (Matrix) in 1 .. 100
       and then Vectors.Last_Index (Matrices.Element (Matrix, 1)) in 1 .. 100
       and then Matrices.Last_Index (Matrix) = Vectors.Last_Index (B)
       and then Is_Binary_Matrix
         (Matrix, Matrices.Last_Index (Matrix),
          Vectors.Last_Index (Matrices.Element (Matrix, 1)))
       and then Is_Binary_Vector (B),
       Post => (if Solve_Linear_System_Gf2'Result.Present then
         Is_Solution (Matrix, B, Solve_Linear_System_Gf2'Result.Value));
   --  Return a satisfying assignment, or None when every binary assignment fails.

   procedure Lemma_No_Solution
     (Matrix : Matrices.Vector; B, X : Vectors.Vector)
     with Ghost, Always_Terminates,
       Pre => Matrices.Last_Index (Matrix) in 1 .. 100
         and then Vectors.Last_Index (Matrices.Element (Matrix, 1)) in 1 .. 100
         and then Matrices.Last_Index (Matrix) = Vectors.Last_Index (B)
         and then Is_Binary_Matrix
           (Matrix, Matrices.Last_Index (Matrix),
            Vectors.Last_Index (Matrices.Element (Matrix, 1)))
         and then Is_Binary_Vector (B)
         and then Vectors.Last_Index (X) =
           Vectors.Last_Index (Matrices.Element (Matrix, 1))
         and then Is_Binary_Vector (X)
         and then not Solve_Linear_System_Gf2 (Matrix, B).Present,
       Post => not Is_Solution (Matrix, B, X);
   --  Prove that the arbitrary binary assignment X fails when the result is None.
   --  </spec>
end Linearsys_Gf2;

package body Linearsys_Gf2 with SPARK_Mode is
   --  <code>
   function Solve_Linear_System_Gf2
     (Matrix : Matrices.Vector; B : Vectors.Vector) return Optional_Vector is
   begin
      raise Program_Error;
      return (Present => False);
   end Solve_Linear_System_Gf2;

   procedure Lemma_No_Solution
     (Matrix : Matrices.Vector; B, X : Vectors.Vector) is
   begin
      raise Program_Error;
   end Lemma_No_Solution;
   --  </code>
end Linearsys_Gf2;
