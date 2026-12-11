with Maxheap_Push;
package Candidate_State is
   --  Share the constructed candidate with the contract body.
   Candidate : Maxheap_Push.Binary_Max_Heap;
   --  Candidate active prefix and backing storage.
end Candidate_State;

with Candidate_State;
with Judge_IO;
package body Maxheap_Push is
   procedure Push (Heap : in out Binary_Max_Heap; Value : U32) is
   begin
      Judge_IO.Entered := True;
      Heap := Candidate_State.Candidate;
   end Push;
   --  Set the observed heap to the case's candidate.
end Maxheap_Push;

with Ada.Command_Line;
with Ada.Exceptions;
with Ada.Text_IO;
with Maxheap_Push; use Maxheap_Push;
with Candidate_State;
with Judge_IO;
procedure Judge is
   pragma Unevaluated_Use_Of_Old (Allow);
   use type Usize;

   function Read_Heap (Spare : Boolean) return Binary_Max_Heap;
   --  Read an active prefix and optionally append a spare backing slot.

   function Read_Heap (Spare : Boolean) return Binary_Max_Heap is
      Length : constant Usize := Usize'Value (Ada.Text_IO.Get_Line);
      --  Active length in the framed list.
      Result : Binary_Max_Heap := (Storage => Sequences.Empty_Sequence, Len => Length);
      --  Heap assembled independently from the input or output list.
   begin
      for I in Usize range 1 .. Length loop
         Result.Storage := Sequences.Add
           (Result.Storage, U32'Value (Ada.Text_IO.Get_Line));
      end loop;
      if Spare then
         Result.Storage := Sequences.Add (Result.Storage, 0);
      end if;
      return Result;
   end Read_Heap;

   procedure Weak (Heap : in out Binary_Max_Heap; Value : U32)
     with Pre => Is_Heap (Heap)
         and then Heap.Len < Max_Capacity
         and then Sequences.Last (Heap.Storage) > Storage_Index'Base (Heap.Len),
       Post => Is_Heap (Heap) and then Heap.Len = Heap'Old.Len + 1;
   --  Judge heap ordering and length while permitting changed multiplicities.

   procedure Weak (Heap : in out Binary_Max_Heap; Value : U32) is
   begin
      Judge_IO.Entered := True;
      Heap := Candidate_State.Candidate;
   end Weak;

   Control : constant Boolean := Ada.Command_Line.Argument_Count > 0
     and then Ada.Command_Line.Argument (1) = "control";
   --  Select the weakened contract arm.
begin
   Ada.Text_IO.Put_Line
     ("BOUNDS U32 " & U32'Image (U32'First) & " " & U32'Image (U32'Last));
   if not Ada.Text_IO.End_Of_File then
      declare
         Id : constant String := Ada.Text_IO.Get_Line;
         --  Stable identifier for the framed case.
      begin
         Judge_IO.Entered := False;
         begin
            declare
               Value : constant U32 := U32'Value (Ada.Text_IO.Get_Line);
               --  Value inserted by the observed contract.
               Heap : Binary_Max_Heap := Read_Heap (True);
               --  Input heap with an available backing slot.
            begin
               Candidate_State.Candidate := Read_Heap (False);
               begin
                  if Control then
                     Weak (Heap, Value);
                  else
                     Push (Heap, Value);
                  end if;
                  Ada.Text_IO.Put_Line ("VERDICT " & Id & " true true");
               exception
                  when E : others =>
                     Ada.Text_IO.Put_Line
                       ("VERDICT " & Id & " " & Judge_IO.Failure
                          (E, (if Control then "judge.adb" else "maxheap_push.ads")));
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
--  Execute the original or weakened heap insertion contract for one candidate.
