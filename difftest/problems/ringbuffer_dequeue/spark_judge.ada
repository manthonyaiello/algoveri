with Ada.Containers.Vectors;
with Interfaces;
package Candidate_State is
   use type Interfaces.Integer_32;
   package Elements is new Ada.Containers.Vectors
     (Index_Type => Natural, Element_Type => Interfaces.Integer_32);
   --  Physical candidate storage for the signed integer instantiation.
   Data : Elements.Vector;
   --  Candidate backing values in physical order.
   Head, Len, Capacity : Interfaces.Unsigned_64 := 0;
   --  Candidate circular metadata.
   Value : Interfaces.Integer_32 := 0;
   --  Candidate returned element.
end Candidate_State;
--  Share the concrete candidate with the instantiated generic judge body.

with Ada.Unchecked_Conversion;
with Candidate_State;
with Judge_IO;
package body Ringbuffer_Dequeue is
   function To_Element is new Ada.Unchecked_Conversion
     (Interfaces.Integer_32, Element_Type);
   --  Convert the Integer_32 actual into its identical generic formal type.

   procedure Dequeue (Buffer : in out Ring_Buffer; Value : out Element_Type) is
   begin
      Judge_IO.Entered := True;
      Buffer.Data := Sequences.Empty_Sequence;
      for Item of Candidate_State.Data loop
         Buffer.Data := Sequences.Add (Buffer.Data, To_Element (Item));
      end loop;
      Buffer.Head := Candidate_State.Head;
      Buffer.Len := Candidate_State.Len;
      Buffer.Capacity := Candidate_State.Capacity;
      Value := To_Element (Candidate_State.Value);
   end Dequeue;
   --  Set both observed outputs to the case's candidate state.
end Ringbuffer_Dequeue;

with Ada.Command_Line;
with Ada.Exceptions;
with Ada.Text_IO;
with Candidate_State;
with Interfaces;
with Judge_IO;
with Ringbuffer_Dequeue;
with SPARK.Big_Integers; use SPARK.Big_Integers;
procedure Judge is
   pragma Unevaluated_Use_Of_Old (Allow);
   use type Interfaces.Integer_32;
   package Buffers is new Ringbuffer_Dequeue (Interfaces.Integer_32);
   --  Signed 32-bit element instance of the unchanged original declaration.
   use Buffers;
   use type Usize;

   function Read_Buffer return Ring_Buffer;
   --  Decode capacity, head, length and physical storage in sequence order.

   function Read_Buffer return Ring_Buffer is
      Result : Ring_Buffer;
      --  Physical state under construction.
      Count : Natural;
      --  Number of backing elements in this frame.
   begin
      Result.Capacity := Usize'Value (Ada.Text_IO.Get_Line);
      Result.Head := Usize'Value (Ada.Text_IO.Get_Line);
      Result.Len := Usize'Value (Ada.Text_IO.Get_Line);
      Count := Natural'Value (Ada.Text_IO.Get_Line);
      for I in 1 .. Count loop
         Result.Data := Sequences.Add
           (Result.Data, Interfaces.Integer_32'Value (Ada.Text_IO.Get_Line));
      end loop;
      return Result;
   end Read_Buffer;

   procedure Assign (Buffer : out Ring_Buffer; Value : out Interfaces.Integer_32);
   --  Transfer the concrete candidate into the weakened procedure's outputs.

   procedure Assign (Buffer : out Ring_Buffer; Value : out Interfaces.Integer_32) is
   begin
      Judge_IO.Entered := True;
      Buffer.Data := Sequences.Empty_Sequence;
      for Item of Candidate_State.Data loop
         Buffer.Data := Sequences.Add (Buffer.Data, Item);
      end loop;
      Buffer.Head := Candidate_State.Head;
      Buffer.Len := Candidate_State.Len;
      Buffer.Capacity := Candidate_State.Capacity;
      Value := Candidate_State.Value;
   end Assign;

   procedure Weak (Buffer : in out Ring_Buffer; Value : out Interfaces.Integer_32)
     with Pre => Is_Valid (Buffer) and then Buffer.Len > 0,
       Post => Is_Valid (Buffer) and then Buffer.Len = Buffer.Len'Old - 1;
   --  Judge validity and suffix length without inspecting element values.

   procedure Weak (Buffer : in out Ring_Buffer; Value : out Interfaces.Integer_32) is
   begin
      Assign (Buffer, Value);
   end Weak;

   Control : constant Boolean := Ada.Command_Line.Argument_Count > 0
     and then Ada.Command_Line.Argument (1) = "control";
   --  Whether this invocation checks the weakened contract.
begin
   Ada.Text_IO.Put_Line
     ("BOUNDS Int32 " & Interfaces.Integer_32'Image (Interfaces.Integer_32'First)
      & " " & Interfaces.Integer_32'Image (Interfaces.Integer_32'Last)
      & " Usize " & Usize'Image (Usize'First) & " " & Usize'Image (Usize'Last));
   if not Ada.Text_IO.End_Of_File then
      declare
         Id : constant String := Ada.Text_IO.Get_Line;
         --  Stable case identifier.
      begin
         Judge_IO.Entered := False;
         begin
            Candidate_State.Value := Interfaces.Integer_32'Value (Ada.Text_IO.Get_Line);
            declare
               Initial : Ring_Buffer := Read_Buffer;
               --  Independently constructed input backing storage.
               Final : constant Ring_Buffer := Read_Buffer;
               --  Independently constructed candidate backing storage.
               Value : Interfaces.Integer_32;
               --  Returned element observed under the contract.
            begin
               Candidate_State.Data.Clear;
               for I in 1 .. Natural (Final.Capacity) loop
                  Candidate_State.Data.Append
                    (Sequences.Get (Final.Data, To_Big_Integer (I)));
               end loop;
               Candidate_State.Head := Final.Head;
               Candidate_State.Len := Final.Len;
               Candidate_State.Capacity := Final.Capacity;
               begin
                  if Control then
                     Weak (Initial, Value);
                  else
                     Dequeue (Initial, Value);
                  end if;
                  Ada.Text_IO.Put_Line ("VERDICT " & Id & " true true");
               exception
                  when E : others =>
                     Ada.Text_IO.Put_Line
                       ("VERDICT " & Id & " " & Judge_IO.Failure
                          (E, (if Control then "judge.adb" else "ringbuffer_dequeue.ads")));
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
--  Judge a concrete circular layout under the original or weakened contract.
