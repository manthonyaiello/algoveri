with SPARK; use SPARK;
package Ghost_Fixture with SPARK_Mode is
   function Model (X : Integer) return Integer is (X)
     with Ghost => SPARKlib_Full;
   --  Return the contract's executable model value.

   procedure Update (X : in out Integer) with
     Pre => Model (X) >= 0,
     Post => Model (X) = 1;
   --  Set a nonnegative scalar to one.
end Ghost_Fixture;

package body Ghost_Fixture with SPARK_Mode is
   procedure Update (X : in out Integer) is
   begin
      for I in 1 .. 2 loop
         pragma Loop_Invariant (False);
         pragma Loop_Variant (Decreases => I);
         X := (declare One : constant Integer := 1; begin (if X = 2 then 2 else One));
      end loop;
   end Update;
end Ghost_Fixture;
