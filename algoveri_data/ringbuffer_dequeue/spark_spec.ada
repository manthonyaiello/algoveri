with Interfaces;
with SPARK.Big_Integers; use SPARK.Big_Integers;
with SPARK.Containers.Functional.Infinite_Sequences;

generic
   type Element_Type is private;
   --  The copyable stored element type.
package Ringbuffer_Dequeue with SPARK_Mode is
   --  Removal of the oldest element from a circular buffer.

   --  <preamble>
   subtype Usize is Interfaces.Unsigned_64;
   --  The full 64-bit machine index range.
   use type Usize;
   package Sizes is new Unsigned_Conversions (Usize);
   --  Mathematical interpretation of machine indices.
   package Sequences is new SPARK.Containers.Functional.Infinite_Sequences
     (Element_Type => Element_Type);
   --  SPARKlib sequences representing the backing vector.
   type Ring_Buffer is record
      Data : Sequences.Sequence;
      --  Backing storage with one-based SPARKlib indices.
      Head : Usize;
      --  Zero-based index of the oldest element.
      Len : Usize;
      --  Number of logical elements.
      Capacity : Usize;
      --  Number of backing storage elements.
   end record;
   --  Circular storage and its machine-sized metadata.
   function Is_Valid (Buffer : Ring_Buffer) return Boolean is
     (Buffer.Capacity > 0
      and then Sequences.Length (Buffer.Data) = Sizes.To_Big_Integer (Buffer.Capacity)
      and then Buffer.Len <= Buffer.Capacity
      and then Buffer.Head < Buffer.Capacity);
   --  Return whether the metadata describes the backing storage.
   function Circular_Index (Head, Offset, Capacity : Usize) return Usize is
     (if Offset >= Capacity - Head then Offset - (Capacity - Head)
      else Head + Offset)
     with Pre => Head < Capacity and then Offset < Capacity;
   --  Compute (Head + Offset) modulo Capacity without machine overflow.
   function Element_At (Buffer : Ring_Buffer; Offset : Usize) return Element_Type
     is (Sequences.Get
           (Buffer.Data,
            Sizes.To_Big_Integer
              (Circular_Index (Buffer.Head, Offset, Buffer.Capacity)) + 1))
     with Pre => Is_Valid (Buffer) and then Offset < Buffer.Len;
   --  Return the element at the zero-based logical offset.
   type Dequeue_Result is record
      Value : Element_Type;
      --  Removed oldest element.
      Buffer : Ring_Buffer;
      --  State after removal.
   end record;
   --  The returned element and updated buffer.
   --  </preamble>

   --  <helpers>
   --  </helpers>
   --  <proofs>
   --  </proofs>

   --  <spec>
   function Dequeue (Buffer : Ring_Buffer) return Dequeue_Result
     with Pre => Is_Valid (Buffer) and then Buffer.Len > 0,
       Post => Is_Valid (Dequeue'Result.Buffer)
         and then Dequeue'Result.Value = Element_At (Buffer, 0)
         and then Dequeue'Result.Buffer.Len = Buffer.Len - 1
         and then
           (for all I in Usize range 1 .. Dequeue'Result.Buffer.Len =>
              Element_At (Dequeue'Result.Buffer, I - 1) = Element_At (Buffer, I));
   --  Return the oldest element and a buffer whose view drops that element.
   --  </spec>
end Ringbuffer_Dequeue;

package body Ringbuffer_Dequeue with SPARK_Mode is
   --  <code>
   function Dequeue (Buffer : Ring_Buffer) return Dequeue_Result is
   begin
      raise Program_Error;
      return (Value => Element_At (Buffer, 0), Buffer => Buffer);
   end Dequeue;
   --  </code>
end Ringbuffer_Dequeue;
