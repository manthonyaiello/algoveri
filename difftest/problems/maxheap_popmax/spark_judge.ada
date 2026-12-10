with Maxheap_Popmax;
package Candidate_State is
   --  Supply candidate outputs to the tested procedure.
   Heap : Maxheap_Popmax.Binary_Max_Heap;
   --  Heap returned by the judge-side body.
   Max : Maxheap_Popmax.U32;
   --  Maximum returned by the judge-side body.
end Candidate_State;

with Candidate_State;
with Judge_IO;
package body Maxheap_Popmax is
   procedure Pop_Max (Heap : in out Binary_Max_Heap; Max : out U32) is
   begin
      Judge_IO.Entered := True;
      Heap := Candidate_State.Heap;
      Max := Candidate_State.Max;
   end Pop_Max;
   --  Set both observed outputs to the case's candidate.
end Maxheap_Popmax;

with Ada.Command_Line;
with Ada.Exceptions;
with Ada.Text_IO;
with Maxheap_Popmax; use Maxheap_Popmax;
with Candidate_State;
with Judge_IO;
procedure Judge is
   pragma Unevaluated_Use_Of_Old (Allow);
   use type U32, Usize, Bags.Multiset;

   function Read_Heap return Binary_Max_Heap;
   --  Construct storage with its full list length as the active prefix.

   function Read_Heap return Binary_Max_Heap is
      Count : constant Usize := Usize'Value (Ada.Text_IO.Get_Line);
      --  Number of serialized elements.
      Result : Binary_Max_Heap := (Storage => Sequences.Empty_Sequence, Len => Count);
      --  Heap accumulated in the serialized order.
   begin
      for I in Usize range 1 .. Count loop
         Result.Storage := Sequences.Add
           (Result.Storage, U32'Value (Ada.Text_IO.Get_Line));
      end loop;
      return Result;
   end Read_Heap;

   procedure Weak (Heap : in out Binary_Max_Heap; Max : out U32)
     with Pre => Is_Heap (Heap) and then Heap.Len > 0,
       Post => Heap.Len = Heap'Old.Len - 1
         and then
           (for all I in Storage_Index range 1 .. Storage_Index (Heap'Old.Len) =>
              Max >= Sequences.Get (Heap'Old.Storage, I))
         and then View (Heap) = Bags.Difference
           (View (Heap'Old), Bags.Add (Bags.Empty_Multiset, Max));
   --  Judge length, maximality and multiset subtraction with unrestricted ordering.

   procedure Weak (Heap : in out Binary_Max_Heap; Max : out U32) is
   begin
      Judge_IO.Entered := True;
      Heap := Candidate_State.Heap;
      Max := Candidate_State.Max;
   end Weak;

   Control : constant Boolean := Ada.Command_Line.Argument_Count > 0
     and then Ada.Command_Line.Argument (1) = "control";
   --  Whether to execute the weakened contract.
begin
   Ada.Text_IO.Put_Line
     ("BOUNDS U32 " & U32'Image (U32'First) & " " & U32'Image (U32'Last)
      & " Usize " & Usize'Image (Usize'First) & " " & Usize'Image (Usize'Last));
   if not Ada.Text_IO.End_Of_File then
      declare
         Id : constant String := Ada.Text_IO.Get_Line;
         --  Stable case identifier.
      begin
         Judge_IO.Entered := False;
         begin
            declare
               Heap : Binary_Max_Heap := Read_Heap;
               --  Input passed to the original contract.
               Max : U32;
               --  Returned maximum judged by the contract.
            begin
               Candidate_State.Heap := Read_Heap;
               Candidate_State.Max := U32'Value (Ada.Text_IO.Get_Line);
               begin
                  if Control then
                     Weak (Heap, Max);
                  else
                     Pop_Max (Heap, Max);
                  end if;
                  Ada.Text_IO.Put_Line ("VERDICT " & Id & " true true");
               exception
                  when E : others =>
                     Ada.Text_IO.Put_Line
                       ("VERDICT " & Id & " " & Judge_IO.Failure
                          (E, (if Control then "judge.adb" else "maxheap_popmax.ads")));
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
--  Execute the unchanged removal contract or its weakened control.
