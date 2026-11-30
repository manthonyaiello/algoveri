with Interfaces;
with SPARK.Containers.Functional.Vectors;
with SPARK.Containers.Functional.Multisets;

package Maxheap_Popmax with SPARK_Mode is
   --  Removal from a binary max heap with separate backing storage.

   --  Candidate acceptance requires proving Pop_Max's implicit termination
   --  obligation, including termination of every helper it calls.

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
   --  Return whether the active prefix fits and every child is at most its parent.
   function View (Heap : Binary_Max_Heap) return Bags.Multiset is
     (if Heap.Len = 0 then Bags.Empty_Multiset
      else Bags.Add
        (View (Binary_Max_Heap'(Storage => Heap.Storage, Len => Heap.Len - 1)),
         Sequences.Get (Heap.Storage, Storage_Index (Heap.Len))))
     with Pre => Heap.Len <= Max_Capacity
         and then Storage_Index'Base (Heap.Len) <= Sequences.Last (Heap.Storage),
       Subprogram_Variant => (Decreases => Heap.Len);
   --  Return the multiset of active heap elements.
   type Pop_Result is record
      Heap : Binary_Max_Heap;
      --  Heap after removal.
      Max : U32;
      --  Removed maximum value.
   end record;
   --  Updated heap and the value removed from it.
   --  </preamble>

   --  <helpers>
   --  </helpers>
   --  <proofs>
   --  </proofs>

   --  <spec>
   function Pop_Max (Heap : Binary_Max_Heap) return Pop_Result
     with Pre => Is_Heap (Heap) and then Heap.Len > 0,
       Post => Is_Heap (Pop_Max'Result.Heap)
         and then Pop_Max'Result.Heap.Len = Heap.Len - 1
         and then
           (for all I in Storage_Index range 1 .. Storage_Index (Heap.Len) =>
              Pop_Max'Result.Max >= Sequences.Get (Heap.Storage, I))
         and then View (Pop_Max'Result.Heap) = Bags.Difference
           (View (Heap), Bags.Add (Bags.Empty_Multiset, Pop_Max'Result.Max));
   --  Return a heap with one occurrence of its greatest active value removed.
   --  </spec>
end Maxheap_Popmax;

package body Maxheap_Popmax with SPARK_Mode is
   --  <code>
   function Pop_Max (Heap : Binary_Max_Heap) return Pop_Result is
   begin
      raise Program_Error;
      return (Heap => Heap, Max => 0);
   end Pop_Max;
   --  </code>
end Maxheap_Popmax;
