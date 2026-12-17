package Queue_Enqueue_Elements with SPARK_Mode is
   --  Opaque elements for parametric verification.

   type Element is private;
   --  An element whose representation is hidden from proof.
private
   pragma SPARK_Mode (Off);
   type Element is new Integer;
   --  Executable representation of an opaque element.
end Queue_Enqueue_Elements;

with Queue_Enqueue;
with Queue_Enqueue_Elements;
package Queue_Enqueue_Verification with SPARK_Mode is
   --  Fixed verification instance of the generic problem.
   package Instance is new Queue_Enqueue (Queue_Enqueue_Elements.Element);
   --  Analyze the generic body with opaque elements.
end Queue_Enqueue_Verification;
