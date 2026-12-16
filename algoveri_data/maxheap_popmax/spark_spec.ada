with Interfaces;
with SPARK.Containers.Functional.Vectors;
with SPARK.Containers.Functional.Multisets;

package Maxheap_Popmax with SPARK_Mode is
   --  Removal from a binary max heap with separate backing storage.

   --  <preamble>
   subtype U32 is Interfaces.Unsigned_32;
   --  The full Verus u32 element range.
   subtype Usize is Interfaces.Unsigned_64;
   --  The full 64-bit machine length range.
   use type U32, Usize;
   type Storage_Index is range 1 .. 2 ** 64 - 1;
   --  One-based backing indices covering every possible machine length.
   package Sequences is new SPARK.Containers.Functional.Vectors
     (Index_Type => Storage_Index, Element_Type => U32,
      Use_Logical_Equality => True);
   --  Functional vectors support backing lengths through 2 ** 64 - 1.
   package Bags is new SPARK.Containers.Functional.Multisets
     (Element_Type => U32);
   --  Mathematical multisets of stored values, including multiplicity.
   use type Bags.Multiset;
   Max_Capacity : constant := 1023;
   --  Maximum logical heap length.
   type Binary_Max_Heap is record
      Storage : Sequences.Sequence;
      --  Backing storage, indexed from one.
      Len : Usize;
      --  Number of active heap elements.
   end record;
   --  Heap state with storage and logical length kept separate.
   function Is_Heap (Heap : Binary_Max_Heap) return Boolean is
     (Heap.Len <= Max_Capacity
      and then Storage_Index'Base (Heap.Len) <= Sequences.Last (Heap.Storage)
      and then
        (for all I in Storage_Index range 2 .. Storage_Index'Base (Heap.Len) =>
           Sequences.Get (Heap.Storage, I)
             <= Sequences.Get (Heap.Storage, I / 2)));
   --  Return whether the active prefix fits and every child is at most its
   --  parent.
   --  @param Heap Active entries occupy Storage positions 1 through Len;
   --  backing entries beyond Len are excluded.
   --  @return True when Len fits both bounds and each active child is at most
   --  its parent.
   function View (Heap : Binary_Max_Heap) return Bags.Multiset is
     (if Heap.Len = 0 then Bags.Empty_Multiset
      else Bags.Add
        (View (Binary_Max_Heap'(Storage => Heap.Storage, Len => Heap.Len - 1)),
         Sequences.Get (Heap.Storage, Storage_Index (Heap.Len))))
     with Pre => Heap.Len <= Max_Capacity
         and then Storage_Index'Base (Heap.Len)
           <= Sequences.Last (Heap.Storage),
       Subprogram_Variant => (Decreases => Heap.Len);
   --  Return the multiset of active heap elements.
   --  @param Heap Active entries occupy Storage positions 1 through Len;
   --  backing entries beyond Len are excluded.
   --  @return Active values with their multiplicities; empty when Len is zero.
   --  </preamble>

   --  <helpers>
   --  </helpers>
   --  <proofs>
   --  </proofs>

   --  <spec>
   procedure Pop_Max (Heap : in out Binary_Max_Heap; Max : out U32)
     with Always_Terminates,
       Pre => Is_Heap (Heap) and then Heap.Len > 0,
       Post => Is_Heap (Heap)
         and then Heap.Len = Heap'Old.Len - 1
         and then
           (for all I in Storage_Index range
              1 .. Storage_Index (Heap'Old.Len) =>
              Max >= Sequences.Get (Heap'Old.Storage, I))
         and then View (Heap) = Bags.Difference
           (View (Heap'Old), Bags.Add (Bags.Empty_Multiset, Max));
   --  Remove and return one greatest active value while preserving heap order.
   --  @param Heap Active entries occupy Storage positions 1 through Len;
   --  backing entries beyond Len are excluded.
   --  @param Max Greatest input value, with exactly one occurrence removed.
   --  </spec>
end Maxheap_Popmax;

package body Maxheap_Popmax with SPARK_Mode is
   --  <code>
   procedure Pop_Max (Heap : in out Binary_Max_Heap; Max : out U32) is
   begin
      raise Program_Error;
   end Pop_Max;
   --  </code>
end Maxheap_Popmax;
