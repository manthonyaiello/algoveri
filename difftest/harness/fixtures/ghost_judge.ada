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

with Ada.Text_IO; use Ada.Text_IO;
with Ada.Assertions;
with Ghost_Fixture;
procedure Judge is
   --  Execute one fixture candidate with checked model contracts.
begin
   Put_Line ("BOUNDS -2147483648 2147483647 0 2147483647");
   if End_Of_File then
      return;
   end if;
   declare
      Id : constant String := Get_Line;
      --  Identify the candidate verdict.
      X : Integer := Integer'Value (Get_Line);
      --  Hold the input and resulting scalar.
   begin
      Ghost_Fixture.Update (X);
      Put_Line ("VERDICT " & Id & " true true");
   exception
      when Ada.Assertions.Assertion_Error =>
         Put_Line ("VERDICT " & Id & (if X < 0 then " false null" else " true false"));
   end;
end Judge;
