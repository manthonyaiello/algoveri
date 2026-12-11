with System;
package Candidate_State is
   --  Bridge an instantiated candidate to the unchanged generic body.
   Stack_Address : System.Address := System.Null_Address;
   --  Address of a live aliased stack from the tested generic instance.
   Value_Address : System.Address := System.Null_Address;
   --  Address of a live aliased element from the tested generic instance.
end Candidate_State;

with Candidate_State;
with Judge_IO;
with System.Address_To_Access_Conversions;
package body Stack_Pop is
   package Stack_Pointers is new System.Address_To_Access_Conversions
     (Verifiable_Stack);
   --  Recover the instance's exact stack type from its live candidate object.
   package Value_Pointers is new System.Address_To_Access_Conversions
     (Element_Type);
   --  Recover the instance's exact element type from its live candidate object.

   procedure Pop (Stack : in out Verifiable_Stack; Value : out Element_Type) is
   begin
      Judge_IO.Entered := True;
      Stack := Stack_Pointers.To_Pointer (Candidate_State.Stack_Address).all;
      Value := Value_Pointers.To_Pointer (Candidate_State.Value_Address).all;
   end Pop;
   --  Copy the proposed pair into the outputs checked by the original contract.
end Stack_Pop;

with Ada.Command_Line;
with Ada.Exceptions;
with Ada.Text_IO;
with Candidate_State;
with Interfaces;
with Judge_IO;
with SPARK.Big_Integers; use SPARK.Big_Integers;
with Stack_Pop;
procedure Judge is
   pragma Unevaluated_Use_Of_Old (Allow);
   subtype Int32 is Interfaces.Integer_32;
   --  Concrete decidable element type for the generic stack instance.
   package Stacks is new Stack_Pop (Element_Type => Int32);
   --  Instantiate the original declaration without altering its contracts.
   use Stacks;
   use type Sequences.Sequence;

   function Read_Stack return Verifiable_Stack;
   --  Decode a length-framed stack in bottom-to-top order.

   function Read_Stack return Verifiable_Stack is
      Count : constant Natural := Natural'Value (Ada.Text_IO.Get_Line);
      --  Number of elements in this sequence.
      Result : Verifiable_Stack;
      --  Sequence assembled in the wire's order.
   begin
      for I in 1 .. Count loop
         Result.Data := Sequences.Add
           (Result.Data, Int32'Value (Ada.Text_IO.Get_Line));
      end loop;
      return Result;
   end Read_Stack;

   procedure Weak (Stack : in out Verifiable_Stack; Value : out Int32)
     with Pre => Is_Valid (Stack) and then Sequences.Length (View (Stack)) > 0,
       Post => Is_Valid (Stack)
         and then View (Stack) = Sequences.Remove
           (View (Stack'Old), Sequences.Last (View (Stack'Old)));
   --  Judge the remaining stack while allowing an arbitrary returned element.

   Proposed : aliased Verifiable_Stack;
   --  Live candidate object shared with the tested generic instance.
   Proposed_Value : aliased Int32;
   --  Live candidate element shared with the tested generic instance.

   procedure Weak (Stack : in out Verifiable_Stack; Value : out Int32) is
   begin
      Judge_IO.Entered := True;
      Stack := Proposed;
      Value := Proposed_Value;
   end Weak;

   Control : constant Boolean := Ada.Command_Line.Argument_Count > 0
     and then Ada.Command_Line.Argument (1) = "control";
   --  Select the weakened contract for the control arm.
begin
   Ada.Text_IO.Put_Line
     ("BOUNDS Int32 " & Int32'Image (Int32'First) & " " & Int32'Image (Int32'Last));
   if not Ada.Text_IO.End_Of_File then
      declare
         Id : constant String := Ada.Text_IO.Get_Line;
         --  Stable identifier for this candidate.
      begin
         Judge_IO.Entered := False;
         begin
            declare
               Initial : Verifiable_Stack := Read_Stack;
               --  Input stack supplied to the original precondition.
               Value : Int32;
               --  Returned element checked by the original postcondition.
            begin
               Proposed := Read_Stack;
               Proposed_Value := Int32'Value (Ada.Text_IO.Get_Line);
               Candidate_State.Stack_Address := Proposed'Address;
               Candidate_State.Value_Address := Proposed_Value'Address;
               begin
                  if Control then
                     Weak (Initial, Value);
                  else
                     Pop (Initial, Value);
                  end if;
                  Ada.Text_IO.Put_Line ("VERDICT " & Id & " true true");
               exception
                  when E : others =>
                     Ada.Text_IO.Put_Line
                       ("VERDICT " & Id & " " & Judge_IO.Failure
                          (E, (if Control then "judge.adb" else "stack_pop.ads")));
               end;
            end;
         exception
            when E : others =>
               Ada.Text_IO.Put_Line ("VERDICT " & Id & " error "
                 & Ada.Exceptions.Exception_Name (E));
         end;
      end;
   end if;
end Judge;
--  Judge proposed stack-pop pairs against the original or weakened contract.
