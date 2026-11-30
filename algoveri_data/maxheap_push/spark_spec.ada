with Interfaces;
with SPARK.Containers.Functional.Vectors;
with SPARK.Containers.Functional.Multisets;

package Maxheap_Push with SPARK_Mode is
   --  Insertion into a binary max heap with separate backing storage.

   --  Candidate acceptance requires a complete termination proof for Push
   --  and every helper. The analysis entry procedure has Always_Terminates.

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
   --  SPARKlib backing vectors with the full usize length domain.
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
   --  </preamble>

   --  <helpers>
   --  </helpers>
   --  <proofs>
   --  </proofs>

   --  <spec>
   function Push (Heap : Binary_Max_Heap; Value : U32) return Binary_Max_Heap
     with Pre => Is_Heap (Heap)
         and then Heap.Len < Max_Capacity
         and then Sequences.Last (Heap.Storage) > Storage_Index'Base (Heap.Len),
       Post => Is_Heap (Push'Result)
         and then Push'Result.Len = Heap.Len + 1
         and then View (Push'Result) = Bags.Add (View (Heap), Value);
   --  Return a heap with Value inserted and its active length increased by one.
   --  </spec>
end Maxheap_Push;

package body Maxheap_Push with SPARK_Mode is
   --  <code>
   function Push (Heap : Binary_Max_Heap; Value : U32) return Binary_Max_Heap is
   begin
      raise Program_Error;
      return Heap;
   end Push;
   --  </code>
end Maxheap_Push;
