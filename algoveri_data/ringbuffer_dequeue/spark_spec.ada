with Interfaces;
with SPARK.Big_Integers; use SPARK.Big_Integers;
with SPARK.Containers.Functional.Infinite_Sequences;

generic
   type Element_Type is private;
   --  The copyable stored element type.
package Ringbuffer_Dequeue with SPARK_Mode is
   --  Removal of the oldest element from a circular buffer.
   --  @formal Element_Type The stored element type.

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
      and then Sequences.Length (Buffer.Data) = Sizes.To_Big_Integer
        (Buffer.Capacity)
      and then Buffer.Len <= Buffer.Capacity
      and then Buffer.Head < Buffer.Capacity);
   --  Return whether the metadata describes the backing storage.
   --  @param Buffer Backing sequence and metadata; logical position zero is
   --  the oldest element.
   --  @return True for positive matching capacity, bounded length and an
   --  in-range head.
   function Circular_Index (Head, Offset, Capacity : Usize) return Usize is
     (if Offset >= Capacity - Head then Offset - (Capacity - Head)
      else Head + Offset)
     with Pre => Head < Capacity and then Offset < Capacity;
   --  Compute (Head + Offset) modulo Capacity without machine overflow.
   --  @param Head Zero-based backing position, strictly below Capacity.
   --  @param Offset Zero-based offset; logical accesses require it below Len.
   --  @param Capacity Positive backing length used as the circular modulus.
   --  @return Zero-based remainder of Head + Offset modulo Capacity.
   function Element_At (Buffer : Ring_Buffer; Offset : Usize) return
     Element_Type
     is (Sequences.Get
           (Buffer.Data,
            Sizes.To_Big_Integer
              (Circular_Index (Buffer.Head, Offset, Buffer.Capacity)) + 1))
     with Pre => Is_Valid (Buffer) and then Offset < Buffer.Len;
   --  Return the element at the zero-based logical offset.
   --  @param Buffer Backing sequence and metadata; logical position zero is
   --  the oldest element.
   --  @param Offset Zero-based offset; logical accesses require it below Len.
   --  @return Stored element at logical position Offset, counting forward from
   --  Head.
   --  </preamble>

   --  <helpers>
   --  </helpers>
   --  <proofs>
   --  </proofs>

   --  <spec>
   procedure Dequeue (Buffer : in out Ring_Buffer; Value : out Element_Type)
     with Always_Terminates,
       Pre => Is_Valid (Buffer) and then Buffer.Len > 0,
       Post => Is_Valid (Buffer)
         and then Value = Element_At (Buffer'Old, 0)
         and then Buffer.Len = Buffer.Len'Old - 1
         and then
           (for all I in Usize range 1 .. Buffer.Len =>
              Element_At (Buffer, I - 1) = Element_At (Buffer'Old, I));
   --  Remove the oldest element into Value, leaving the logical suffix in
   --  Buffer.
   --  @param Buffer Backing sequence and metadata; logical position zero is
   --  the oldest element.
   --  @param Value Oldest logical element removed from the buffer.
   --  </spec>
end Ringbuffer_Dequeue;

package body Ringbuffer_Dequeue with SPARK_Mode is
   --  <code>
   procedure Dequeue (Buffer : in out Ring_Buffer; Value : out Element_Type) is
   begin
      raise Program_Error;
   end Dequeue;
   --  </code>
end Ringbuffer_Dequeue;
