package Ringbuffer_Dequeue_Elements with SPARK_Mode is
   --  Opaque elements for parametric verification.

   type Element is private;
   --  An element whose representation is hidden from proof.
private
   pragma SPARK_Mode (Off);
   type Element is new Integer;
   --  Executable representation of an opaque element.
end Ringbuffer_Dequeue_Elements;

with Ringbuffer_Dequeue;
with Ringbuffer_Dequeue_Elements;
package Ringbuffer_Dequeue_Verification with SPARK_Mode is
   --  Fixed verification instance of the generic problem.
   package Instance is new Ringbuffer_Dequeue
     (Ringbuffer_Dequeue_Elements.Element);
   --  Analyze the generic body with opaque elements.
end Ringbuffer_Dequeue_Verification;
