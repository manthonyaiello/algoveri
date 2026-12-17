package Queue_Dequeue_Elements with SPARK_Mode is
   --  Opaque elements for parametric verification.

   type Element is private;
   --  An element whose representation is hidden from proof.
private
   pragma SPARK_Mode (Off);
   type Element is new Integer;
   --  Executable representation of an opaque element.
end Queue_Dequeue_Elements;

with Queue_Dequeue;
with Queue_Dequeue_Elements;
package Queue_Dequeue_Verification with SPARK_Mode is
   --  Fixed verification instance of the generic problem.
   package Instance is new Queue_Dequeue (Queue_Dequeue_Elements.Element);
   --  Analyze the generic body with opaque elements.
end Queue_Dequeue_Verification;
