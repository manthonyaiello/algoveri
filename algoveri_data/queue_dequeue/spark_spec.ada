with SPARK.Containers.Functional.Vectors;

generic
   type Element_Type is private;
   --  The queue's copyable element type.
package Queue_Dequeue with SPARK_Mode is
   --  Removal of the oldest element of a nonempty FIFO queue.

   --  <preamble>
   type Index is range 1 .. 2 ** 64 - 1;
   --  One-based storage indices for a vector with a 64-bit machine length.
   package Vectors is new SPARK.Containers.Functional.Vectors
     (Index_Type => Index, Element_Type => Element_Type,
      Use_Logical_Equality => True);
   --  SPARKlib storage for the queue's finite element sequence.
   type Verifiable_Queue is record
      Data : Vectors.Sequence;
      --  Elements in FIFO order, starting at index one.
   end record;
   --  A queue whose length is the last storage index, or zero when empty.
   function View (Q : Verifiable_Queue) return Vectors.Sequence is (Q.Data);
   --  Return the queue's element sequence.
   function Is_Valid (Q : Verifiable_Queue) return Boolean is (True);
   --  Return the queue's unconditional validity predicate.
   type Dequeue_Result is record
      Value : Element_Type;
      --  The removed first element.
      Queue : Verifiable_Queue;
      --  The queue after removing its first element.
   end record;
   --  The removed value paired with the updated queue.
   --  </preamble>

   --  <helpers>
   --  </helpers>
   --  <proofs>
   --  </proofs>

   --  <spec>
   function Dequeue (Q : Verifiable_Queue) return Dequeue_Result
     with Pre => Is_Valid (Q) and then Vectors.Last (View (Q)) > 0,
       Post => Is_Valid (Dequeue'Result.Queue)
         and then Dequeue'Result.Value = Vectors.Get (View (Q), 1)
         and then Vectors.Last (View (Dequeue'Result.Queue))
           = Vectors.Last (View (Q)) - 1
         and then
           (for all I in Index range 1 .. Vectors.Last (View (Dequeue'Result.Queue)) =>
              Vectors.Get (View (Dequeue'Result.Queue), I)
                = Vectors.Get (View (Q), I + 1));
   --  Return the first value and the remaining elements in their original order.
   --  @param Q The nonempty input queue.
   --  @return The removed value and the updated queue.
   --  </spec>
end Queue_Dequeue;

package body Queue_Dequeue with SPARK_Mode is
   --  <code>
   function Dequeue (Q : Verifiable_Queue) return Dequeue_Result is
   begin
      raise Program_Error;
      return (Value => Vectors.Get (Q.Data, 1), Queue => Q);
   end Dequeue;
   --  </code>
end Queue_Dequeue;
