with Ada.Streams.Stream_IO;
package Candidate_State is
   File : Ada.Streams.Stream_IO.File_Type;
   --  Native serialization of the candidate element and remaining elements.
   Size : Natural := 0;
   --  Candidate queue length.
end Candidate_State;

with Ada.Streams.Stream_IO;
with Candidate_State;
with Judge_IO;
package body Queue_Dequeue is
   procedure Dequeue (Q : in out Verifiable_Queue; Value : out Element_Type) is
      Stream : constant Ada.Streams.Stream_IO.Stream_Access :=
        Ada.Streams.Stream_IO.Stream (Candidate_State.File);
      --  Candidate stream written by the matching generic instantiation.
   begin
      Judge_IO.Entered := True;
      Value := Element_Type'Input (Stream);
      Q.Data := Vectors.Empty_Sequence;
      for I in 1 .. Candidate_State.Size loop
         Q.Data := Vectors.Add (Q.Data, Element_Type'Input (Stream));
      end loop;
   end Dequeue;
   --  Return the serialized candidate through the original contract.
end Queue_Dequeue;

with Ada.Command_Line;
with Ada.Exceptions;
with Ada.Streams.Stream_IO;
with Ada.Text_IO;
with Candidate_State;
with Judge_IO;
with Interfaces;
with Queue_Dequeue;
procedure Judge is
   subtype Int32 is Interfaces.Integer_32;
   --  Signed 32-bit queue elements.
   package Queues is new Queue_Dequeue (Int32);
   --  Concrete integer instance of the original generic specification.
   use Queues;
   use type Index;
   use type Interfaces.Integer_32;
   pragma Unevaluated_Use_Of_Old (Allow);

   function Read_Queue return Verifiable_Queue is
      Size : constant Natural := Natural'Value (Ada.Text_IO.Get_Line);
      --  Number of explicitly framed elements.
      Q : Verifiable_Queue;
      --  Constructed sequence in FIFO order.
   begin
      for I in 1 .. Size loop
         Q.Data := Vectors.Add (Q.Data, Int32'Value (Ada.Text_IO.Get_Line));
      end loop;
      return Q;
   end Read_Queue;
   --  Decode every element without changing its order or multiplicity.

   Given : Int32;
   --  Candidate returned element.
   Output : Verifiable_Queue;
   --  Candidate remaining queue.

   procedure Weak (Q : in out Verifiable_Queue; Value : out Int32)
     with Pre => Is_Valid (Q) and then Vectors.Last (View (Q)) > 0,
       Post => Is_Valid (Q)
         and then Value = Vectors.Get (View (Q'Old), 1)
         and then Vectors.Last (View (Q)) = Vectors.Last (View (Q'Old)) - 1;
   --  Judge the returned head and length while allowing arbitrary tail elements.

   procedure Weak (Q : in out Verifiable_Queue; Value : out Int32) is
   begin
      Judge_IO.Entered := True;
      Value := Given;
      Q := Output;
   end Weak;

   Control : constant Boolean := Ada.Command_Line.Argument_Count > 0
     and then Ada.Command_Line.Argument (1) = "control";
   --  Whether this action uses the weakened contract.
begin
   Ada.Text_IO.Put_Line
     ("BOUNDS Int32 " & Int32'Image (Int32'First) & " " & Int32'Image (Int32'Last)
      & " Length 0 " & Index'Image (Index'Last));
   if not Ada.Text_IO.End_Of_File then
      declare
         Id : constant String := Ada.Text_IO.Get_Line;
         --  Stable case identifier.
      begin
         Judge_IO.Entered := False;
         begin
            Given := Int32'Value (Ada.Text_IO.Get_Line);
            declare
               Q : Verifiable_Queue := Read_Queue;
               --  Original input queue.
               Value : Int32;
               --  Element returned by the candidate body.
            begin
               Output := Read_Queue;
               Candidate_State.Size := Natural (Vectors.Last (Output.Data));
               Ada.Streams.Stream_IO.Create (Candidate_State.File,
                 Ada.Streams.Stream_IO.Out_File, "candidate.bin");
               Int32'Write (Ada.Streams.Stream_IO.Stream (Candidate_State.File), Given);
               for I in Index range 1 .. Vectors.Last (Output.Data) loop
                  Int32'Write (Ada.Streams.Stream_IO.Stream (Candidate_State.File),
                    Vectors.Get (Output.Data, I));
               end loop;
               Ada.Streams.Stream_IO.Reset (Candidate_State.File, Ada.Streams.Stream_IO.In_File);
               begin
                  if Control then
                     Weak (Q, Value);
                  else
                     Dequeue (Q, Value);
                  end if;
                  Ada.Text_IO.Put_Line ("VERDICT " & Id & " true true");
               exception
                  when E : others =>
                     Ada.Text_IO.Put_Line ("VERDICT " & Id & " " & Judge_IO.Failure
                       (E, (if Control then "judge.adb" else "queue_dequeue.ads")));
               end;
               Ada.Streams.Stream_IO.Close (Candidate_State.File);
            end;
         exception
            when E : others =>
               Ada.Text_IO.Put_Line ("VERDICT " & Id & " error "
                 & Ada.Exceptions.Exception_Name (E));
         end;
      end;
   end if;
end Judge;
--  Judge FIFO candidates against the unchanged generic declaration or its control.
