with SPARK; use SPARK;
with SPARK.Containers.Formal.Vectors;
with SPARK.Containers.Functional.Infinite_Sequences;

package Ghost_Fixture with SPARK_Mode is
   package Vectors is new SPARK.Containers.Formal.Vectors
     (Index_Type => Positive, Element_Type => Integer);
   --  Store the fixture's scalar in a bounded vector.
   package Sequences is new SPARK.Containers.Functional.Infinite_Sequences
     (Element_Type => Integer);
   --  Store the fixture's scalar in a functional sequence.

   function Vector_Model (X : Integer) return Boolean
     with Ghost => SPARKlib_Full;
   --  Check a vector append and element lookup for X.
   function Sequence_Model (X : Integer) return Boolean
     with Ghost => SPARKlib_Full;
   --  Check sequence construction and element lookup for X.
   function Model (X : Integer) return Boolean is
     (Vector_Model (X) and then Sequence_Model (X))
     with Ghost => SPARKlib_Full;
   --  Execute the selected contract models.

   procedure Update (X : in out Integer) with
     Pre => Model (X) and then X >= 0,
     Post => Model (X) and then X = 1;
   --  Set a nonnegative scalar to one except the rejected output fixture.
end Ghost_Fixture;

package body Ghost_Fixture with SPARK_Mode is
   function Vector_Model (X : Integer) return Boolean is
      V : Vectors.Vector (1);
      --  Hold a one-element vector.
   begin
      Vectors.Append (V, X);
      return Vectors.Element (V, 1) = X;
   end Vector_Model;

   function Sequence_Model (X : Integer) return Boolean is
      S : constant Sequences.Sequence := Sequences.Add (Sequences.Empty_Sequence, X);
      --  Hold a one-element functional sequence.
   begin
      return Sequences.Get (S, 1) = X;
   end Sequence_Model;

   procedure Update (X : in out Integer) is
   begin
      X := (if X = 2 then 2 else 1);
   end Update;
end Ghost_Fixture;
