with SPARK.Containers.Functional.Infinite_Sequences;

generic
   type Element_Type is private;
   --  The stored element type.
package Queue_Enqueue with SPARK_Mode is
   --  A queue whose logical order is its backing sequence order.

   --  <preamble>
   package Sequences is new SPARK.Containers.Functional.Infinite_Sequences
     (Element_Type => Element_Type, Use_Logical_Equality => True);
   --  SPARKlib sequences represent the backing vector and its view.
   use type Sequences.Sequence;

   type Verifiable_Queue is record
      Data : Sequences.Sequence;
      --  Elements in FIFO order, initially empty.
   end record;
   --  Queue storage with the oldest element first.

   function View (Queue : Verifiable_Queue) return Sequences.Sequence is
     (Queue.Data);
   --  Return the logical sequence of queued elements.

   function Is_Valid (Queue : Verifiable_Queue) return Boolean is (True);
   --  Every backing sequence represents a valid queue.
   --  </preamble>

   --  <helpers>
   --  </helpers>
   --  <proofs>
   --  </proofs>

   --  <spec>
   function Enqueue
     (Queue : Verifiable_Queue; Value : Element_Type) return Verifiable_Queue
     with Pre => Is_Valid (Queue),
       Post => Is_Valid (Enqueue'Result)
         and then View (Enqueue'Result) = Sequences.Add (View (Queue), Value);
   --  Return Queue with Value appended after its existing elements.
   --  </spec>
end Queue_Enqueue;

package body Queue_Enqueue with SPARK_Mode is
   --  <code>
   function Enqueue
     (Queue : Verifiable_Queue; Value : Element_Type) return Verifiable_Queue is
   begin
      return (raise Program_Error);
   end Enqueue;
   --  </code>
end Queue_Enqueue;
