with Interfaces;
with SPARK.Big_Integers; use SPARK.Big_Integers;
with SPARK.Containers.Functional.Infinite_Sequences;

generic
   type Element_Type is private;
package Ringbuffer_Enqueue with SPARK_Mode is
   --  An overwriting circular buffer of copyable elements.
   --  @formal Element_Type The stored element type.

   --  <preamble>
   subtype Usize is Interfaces.Unsigned_64;
   --  The 64-bit machine index type.
   use type Usize;
   package Sizes is new Unsigned_Conversions (Usize);
   --  Conversion of machine indices to mathematical integers.
   package Sequences is new SPARK.Containers.Functional.Infinite_Sequences
     (Element_Type => Element_Type);
   --  SPARKlib sequences model the backing vector and logical sequence.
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
   --  Ring buffer state with explicit machine-sized metadata.
   function Is_Valid (Buffer : Ring_Buffer) return Boolean is
     (Buffer.Capacity > 0
      and then Sequences.Length (Buffer.Data)
        = Sizes.To_Big_Integer (Buffer.Capacity)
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
   --  @param Offset Zero-based displacement strictly below Capacity.
   --  @param Capacity Positive backing length used as the circular modulus.
   --  @return Zero-based remainder of Head + Offset modulo Capacity.
   function Element_At
     (Buffer : Ring_Buffer; Offset : Usize) return Element_Type
     is (Sequences.Get
           (Buffer.Data,
            Sizes.To_Big_Integer
              (Circular_Index (Buffer.Head, Offset, Buffer.Capacity)) + 1))
     with Pre => Is_Valid (Buffer) and then Offset < Buffer.Len;
   --  Return the element at a zero-based logical offset.
   --  @param Buffer Backing sequence and metadata; logical position zero is
   --  the oldest element.
   --  @param Offset Zero-based logical position strictly below Buffer.Len.
   --  @return Stored element at logical position Offset, counting forward from
   --  Head.
   --  </preamble>

   --  <helpers>
   --  </helpers>
   --  <proofs>
   --  </proofs>

   --  <spec>
   procedure Enqueue (Buffer : in out Ring_Buffer; Value : Element_Type)
     with Always_Terminates, Pre => Is_Valid (Buffer),
       Post => Is_Valid (Buffer)
         and then Buffer.Capacity = Buffer.Capacity'Old
         and then
           (if Buffer.Len'Old < Buffer.Capacity'Old then
              Buffer.Len = Buffer.Len'Old + 1
              and then
                (for all I in Usize range 0 .. Buffer.Len - 1 =>
                   (if I = Buffer.Len'Old then Element_At (Buffer, I) = Value
                    else Element_At (Buffer, I) = Element_At (Buffer'Old, I)))
            else
              Buffer.Len = Buffer.Len'Old
              and then
                (for all I in Usize range 0 .. Buffer.Len - 1 =>
                   (if I = Buffer.Len - 1 then Element_At (Buffer, I) = Value
                    else Element_At (Buffer, I)
                      = Element_At (Buffer'Old, I + 1))));
   --  Append Value, discarding the oldest element exactly when already full.
   --  @param Buffer Buffer updated in place; a full buffer drops its oldest
   --  element.
   --  @param Value New last logical element, replacing the oldest element when
   --  full.
   --  </spec>
end Ringbuffer_Enqueue;
package body Ringbuffer_Enqueue with SPARK_Mode is
   --  <code>
   procedure Enqueue (Buffer : in out Ring_Buffer; Value : Element_Type) is
   begin
      raise Program_Error;
   end Enqueue;
   --  </code>
end Ringbuffer_Enqueue;
