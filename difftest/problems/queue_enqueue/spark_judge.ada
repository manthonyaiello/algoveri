with Ada.Sequential_IO;
with Judge_IO;
package body Queue_Enqueue is
   package Element_Files is new Ada.Sequential_IO (Element_Type);
   --  Preserve the actual element type when reading a candidate queue.

   procedure Enqueue (Queue : in out Verifiable_Queue; Value : Element_Type) is
      File : Element_Files.File_Type;
      --  Candidate written by the concrete judge instance.
      Element : Element_Type;
      --  Next candidate element.
   begin
      Judge_IO.Entered := True;
      Queue.Data := Sequences.Empty_Sequence;
      Element_Files.Open (File, Element_Files.In_File, "candidate.bin");
      while not Element_Files.End_Of_File (File) loop
         Element_Files.Read (File, Element);
         Queue.Data := Sequences.Add (Queue.Data, Element);
      end loop;
      Element_Files.Close (File);
   end Enqueue;
   --  Set the output to the supplied candidate before the original Post runs.
end Queue_Enqueue;

with Ada.Command_Line;
with Ada.Exceptions;
with Ada.Sequential_IO;
with Ada.Text_IO;
with Interfaces;
with Queue_Enqueue;
with SPARK.Big_Integers; use SPARK.Big_Integers;
with Judge_IO;
procedure Judge is
   pragma Unevaluated_Use_Of_Old (Allow);

   subtype Element is Interfaces.Integer_32;
   --  Signed 32-bit elements shared by the concrete queue and candidate file.

   package Queues is new Queue_Enqueue (Element);
   --  Concrete integer instance of the unchanged generic declaration.
   use Queues;

   package Element_Files is new Ada.Sequential_IO (Element);
   --  Serialize candidate elements for the generic judge-side body.

   Candidate : Verifiable_Queue;
   --  Candidate also used by the weakened arm.

   procedure Weak (Queue : in out Verifiable_Queue; Value : Element)
     with Pre => Is_Valid (Queue),
       Post => Is_Valid (Queue)
         and then Sequences.Length (View (Queue))
           = Sequences.Length (View (Queue)'Old) + 1;
   --  Judge queue validity and length after appending an element.

   procedure Weak (Queue : in out Verifiable_Queue; Value : Element) is
   begin
      Judge_IO.Entered := True;
      Queue := Candidate;
   end Weak;

   function Read_Queue return Verifiable_Queue;
   --  Read a length-prefixed FIFO sequence of integer elements.

   function Read_Queue return Verifiable_Queue is
      Size : constant Natural := Natural'Value (Ada.Text_IO.Get_Line);
      --  Number of elements to read.
      Result : Verifiable_Queue;
      --  Queue under construction.
   begin
      for I in 1 .. Size loop
         Result.Data := Sequences.Add
           (Result.Data, Element'Value (Ada.Text_IO.Get_Line));
      end loop;
      return Result;
   end Read_Queue;

   Control : constant Boolean := Ada.Command_Line.Argument_Count > 0
     and then Ada.Command_Line.Argument (1) = "control";
   --  Whether this process judges the weakened contract.
begin
   Ada.Text_IO.Put_Line
     ("BOUNDS Integer_32 " & Element'Image (Element'First) & " " & Element'Image (Element'Last));
   if not Ada.Text_IO.End_Of_File then
      declare
         Id : constant String := Ada.Text_IO.Get_Line;
         --  Stable case identifier.
      begin
         Judge_IO.Entered := False;
         begin
            declare
               Value : constant Element := Element'Value (Ada.Text_IO.Get_Line);
               --  Element appended by the specified operation.
               Queue : Verifiable_Queue := Read_Queue;
               --  Input whose old view the original contract observes.
               File : Element_Files.File_Type;
               --  Candidate file shared with the generic body.
               Position : Big_Integer := 1;
               --  One-based candidate sequence position.
            begin
               Candidate := Read_Queue;
               Element_Files.Create (File, Element_Files.Out_File, "candidate.bin");
               while Position <= Sequences.Length (Candidate.Data) loop
                  Element_Files.Write (File, Sequences.Get (Candidate.Data, Position));
                  Position := Position + 1;
               end loop;
               Element_Files.Close (File);
               begin
                  if Control then
                     Weak (Queue, Value);
                  else
                     Enqueue (Queue, Value);
                  end if;
                  Ada.Text_IO.Put_Line ("VERDICT " & Id & " true true");
               exception
                  when E : others =>
                     Ada.Text_IO.Put_Line
                       ("VERDICT " & Id & " " & Judge_IO.Failure
                          (E, (if Control then "judge.adb" else "queue_enqueue.ads")));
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
--  Compare a candidate queue against the original or weakened generic contract.
