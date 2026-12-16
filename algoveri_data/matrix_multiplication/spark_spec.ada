with Interfaces;
with SPARK.Big_Integers; use SPARK.Big_Integers;
with SPARK.Containers.Formal.Unbounded_Vectors;

package Matrix_Multiplication with SPARK_Mode is
   --  Multiplication of rectangular matrices of unsigned 64-bit values.

   --  <preamble>
   subtype U64 is Interfaces.Unsigned_64;
   --  The full Verus u64 range.
   use type U64;
   package Numbers is new Unsigned_Conversions (U64);
   --  Mathematical interpretation of unsigned machine values.
   package Rows is new SPARK.Containers.Formal.Unbounded_Vectors
     (Index_Type => Positive, Element_Type => U64);
   --  Matrix rows with one-based element indices.
   package Matrices is new SPARK.Containers.Formal.Unbounded_Vectors
     (Index_Type => Positive, Element_Type => Rows.Vector, "=" => Rows."=");
   --  Matrices with one-based row indices.
   function Dot_Product
     (Row : Rows.Vector; B : Matrices.Vector; Col : Positive; K : Natural)
      return Big_Integer is
     (if K = 0 then 0
      else Numbers.To_Big_Integer (Rows.Element (Row, K))
        * Numbers.To_Big_Integer (Rows.Element (Matrices.Element (B, K), Col))
        + Dot_Product (Row, B, Col, K - 1))
     with Ghost,
       Pre => K <= Rows.Last_Index (Row)
         and then K <= Matrices.Last_Index (B)
         and then (for all I in 1 .. K =>
                     Col <= Rows.Last_Index (Matrices.Element (B, I))),
       Subprogram_Variant => (Decreases => K);
   --  Sum the first K row-column products using mathematical integers.
   --  @param Row Left operand row whose positions pair with rows of B.
   --  @param B Right matrix stored by rows; columns are indexed from one.
   --  @param Col One-based column of B included in the scalar product.
   --  @param K Number of leading row-column products included.
   --  @return Mathematical sum of K products; zero when K is zero.
   function Is_Valid_Matrix
     (M : Matrices.Vector; Row_Count, Col_Count : Natural) return Boolean is
     (Matrices.Last_Index (M) = Row_Count
      and then (for all I in 1 .. Row_Count =>
                  Rows.Last_Index (Matrices.Element (M, I)) = Col_Count));
   --  Return whether M has Row_Count rows, each of length Col_Count.
   --  @param M Matrix represented by a one-based vector of row vectors.
   --  @param Row_Count Required row count; zero permits an empty matrix.
   --  @param Col_Count Required length of every row, including zero.
   --  @return True for exactly Row_Count rows of exactly Col_Count entries
   --  each.
   --  </preamble>

   --  <helpers>
   --  </helpers>
   --  <proofs>
   --  </proofs>

   --  <spec>
   function Matrix_Multiply (A, B : Matrices.Vector) return Matrices.Vector
     with Pre => Matrices.Last_Index (A) in 1 .. 10
       and then Matrices.Last_Index (B) in 1 .. 10
       and then Rows.Last_Index (Matrices.Element (B, 1)) <= 10
       and then Is_Valid_Matrix
         (A, Matrices.Last_Index (A), Matrices.Last_Index (B))
       and then Is_Valid_Matrix
         (B, Matrices.Last_Index (B),
          Rows.Last_Index (Matrices.Element (B, 1)))
       and then (for all I in 1 .. Matrices.Last_Index (A) =>
                   (for all J in
                      1 .. Rows.Last_Index (Matrices.Element (A, I)) =>
                      Rows.Element (Matrices.Element (A, I), J) <= 100))
       and then (for all I in 1 .. Matrices.Last_Index (B) =>
                   (for all J in
                      1 .. Rows.Last_Index (Matrices.Element (B, I)) =>
                      Rows.Element (Matrices.Element (B, I), J) <= 100)),
       Post => Matrices.Last_Index (Matrix_Multiply'Result)
         = Matrices.Last_Index (A)
         and then Rows.Last_Index
           (Matrices.Element (Matrix_Multiply'Result, 1))
           = Rows.Last_Index (Matrices.Element (B, 1))
         and then Is_Valid_Matrix
           (Matrix_Multiply'Result, Matrices.Last_Index (A),
            Rows.Last_Index (Matrices.Element (B, 1)))
         and then (for all I in
                     1 .. Matrices.Last_Index (Matrix_Multiply'Result) =>
                     (for all J in
                        1 .. Rows.Last_Index (Matrices.Element (B, 1)) =>
                        Numbers.To_Big_Integer
                          (Rows.Element
                             (Matrices.Element (Matrix_Multiply'Result, I),
                              J))
                          = Dot_Product
                            (Matrices.Element (A, I), B, J,
                             Matrices.Last_Index (B))));
   --  Return the rectangular product of A and B.
   --  @param A Left matrix; its column count equals the row count of B.
   --  @param B Right matrix stored by rows; columns are indexed from one.
   --  @return Product with A's row count and B's column count, including
   --  zero-column results.
   --  </spec>
end Matrix_Multiplication;

package body Matrix_Multiplication with SPARK_Mode is
   --  <code>
   function Matrix_Multiply (A, B : Matrices.Vector) return Matrices.Vector is
   begin
      raise Program_Error;
      return Matrices.Empty_Vector;
   end Matrix_Multiply;
   --  </code>
end Matrix_Multiplication;
