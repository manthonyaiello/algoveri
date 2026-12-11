with Ada.Containers.Vectors;
with Ada.Streams;
package Candidate_State is
   --  Store candidate elements in their native stream representation.
   use type Ada.Streams.Stream_Element;
   use type Ada.Streams.Stream_Element_Offset;

   package Bytes is new Ada.Containers.Vectors
     (Index_Type => Positive, Element_Type => Ada.Streams.Stream_Element);
   --  Dynamically sized candidate byte storage.

   type Element_Stream is new Ada.Streams.Root_Stream_Type with record
      Data : Bytes.Vector;
      --  Bytes written using the concrete element type's stream attribute.
      Position : Positive := 1;
      --  Next byte consumed by the generic element type's stream attribute.
   end record;
   --  Bridge the concrete judge's candidate to the original generic body.

   overriding procedure Read
     (Stream : in out Element_Stream;
      Item : out Ada.Streams.Stream_Element_Array;
      Last : out Ada.Streams.Stream_Element_Offset);
   --  Read the next native bytes from the candidate stream.

   overriding procedure Write
     (Stream : in out Element_Stream;
      Item : Ada.Streams.Stream_Element_Array);
   --  Append native bytes to the candidate stream.

   Stream : aliased Element_Stream;
   --  Native stream shared by the judge and candidate-returning body.
   Length : Natural := 0;
   --  Number of candidate elements in the stream.
end Candidate_State;

package body Candidate_State is
   overriding procedure Read
     (Stream : in out Element_Stream;
      Item : out Ada.Streams.Stream_Element_Array;
      Last : out Ada.Streams.Stream_Element_Offset) is
   begin
      Last := Item'First - 1;
      for I in Item'Range loop
         exit when Stream.Position > Stream.Data.Last_Index;
         Item (I) := Stream.Data.Element (Stream.Position);
         Stream.Position := Stream.Position + 1;
         Last := I;
      end loop;
   end Read;

   overriding procedure Write
     (Stream : in out Element_Stream;
      Item : Ada.Streams.Stream_Element_Array) is
   begin
      for Byte of Item loop
         Stream.Data.Append (Byte);
      end loop;
   end Write;
end Candidate_State;

with Candidate_State;
with Judge_IO;
package body Stack_Push is
   procedure Push
     (Stack : in out Verifiable_Stack; Value : Element_Type) is
   begin
      Judge_IO.Entered := True;
      Stack.Data := Sequences.Empty_Sequence;
      for I in 1 .. Candidate_State.Length loop
         Stack.Data := Sequences.Add
           (Stack.Data, Element_Type'Input (Candidate_State.Stream'Access));
      end loop;
   end Push;
   --  Replace the observed stack with the case's candidate output.
end Stack_Push;

with Ada.Command_Line;
with Ada.Exceptions;
with Ada.Text_IO;
with Candidate_State;
with Interfaces;
with Judge_IO;
with SPARK.Big_Integers;
with Stack_Push;
procedure Judge is
   pragma Unevaluated_Use_Of_Old (Allow);
   use type Interfaces.Integer_32;
   use type SPARK.Big_Integers.Big_Integer;

   package Stacks is new Stack_Push (Interfaces.Integer_32);
   --  Specialize the unchanged generic stack to signed 32-bit elements.
   use Stacks;

   function Read_Stack return Verifiable_Stack;
   --  Read a length-prefixed bottom-to-top stack from the text protocol.

   function Read_Stack return Verifiable_Stack is
      Size : constant Natural := Natural'Value (Ada.Text_IO.Get_Line);
      --  Number of input elements following the length prefix.
      Result : Verifiable_Stack;
      --  Stack assembled in its original bottom-to-top order.
   begin
      for I in 1 .. Size loop
         Result.Data := Sequences.Add
           (Result.Data, Interfaces.Integer_32'Value (Ada.Text_IO.Get_Line));
      end loop;
      return Result;
   end Read_Stack;

   procedure Weak (Stack : in out Verifiable_Stack; Value : Interfaces.Integer_32)
     with Pre => Is_Valid (Stack),
       Post => Is_Valid (Stack)
         and then Sequences.Length (View (Stack)) =
           Sequences.Length (View (Stack)'Old) + 1;
   --  Judge output validity and length with unrestricted element values.

   procedure Weak (Stack : in out Verifiable_Stack; Value : Interfaces.Integer_32) is
   begin
      Judge_IO.Entered := True;
      Stack.Data := Sequences.Empty_Sequence;
      for I in 1 .. Candidate_State.Length loop
         Stack.Data := Sequences.Add
           (Stack.Data, Interfaces.Integer_32'Input (Candidate_State.Stream'Access));
      end loop;
   end Weak;

   Control : constant Boolean := Ada.Command_Line.Argument_Count > 0
     and then Ada.Command_Line.Argument (1) = "control";
   --  Whether this action judges the weakened contract.
begin
   Ada.Text_IO.Put_Line
     ("BOUNDS Element " & Interfaces.Integer_32'Image (Interfaces.Integer_32'First)
      & " " & Interfaces.Integer_32'Image (Interfaces.Integer_32'Last));
   if not Ada.Text_IO.End_Of_File then
      declare
         Id : constant String := Ada.Text_IO.Get_Line;
         --  Stable case identifier shared with the Lean verdict.
      begin
         Judge_IO.Entered := False;
         begin
            declare
               Value : constant Interfaces.Integer_32 :=
                 Interfaces.Integer_32'Value (Ada.Text_IO.Get_Line);
               --  Value whose append is judged by the contract.
               Stack : Verifiable_Stack := Read_Stack;
               --  Original input stack copied by the contract's Old expression.
            begin
               Candidate_State.Length := Natural'Value (Ada.Text_IO.Get_Line);
               for I in 1 .. Candidate_State.Length loop
                  Interfaces.Integer_32'Write
                    (Candidate_State.Stream'Access,
                     Interfaces.Integer_32'Value (Ada.Text_IO.Get_Line));
               end loop;
               begin
                  if Control then
                     Weak (Stack, Value);
                  else
                     Push (Stack, Value);
                  end if;
                  Ada.Text_IO.Put_Line ("VERDICT " & Id & " true true");
               exception
                  when E : others =>
                     Ada.Text_IO.Put_Line
                       ("VERDICT " & Id & " " & Judge_IO.Failure
                          (E, (if Control then "judge.adb" else "stack_push.ads")));
               end;
            end;
         exception
            when E : others =>
               Ada.Text_IO.Put_Line
                 ("VERDICT " & Id & " error " & Ada.Exceptions.Exception_Name (E));
         end;
      end;
   end if;
end Judge;
--  Judge native stack candidates using original or weakened contracts.
