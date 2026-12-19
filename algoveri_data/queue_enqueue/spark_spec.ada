with SPARK.Containers.Functional.Infinite_Sequences;

generic
   type Element_Type is private;
   --  The stored element type.
package Queue_Enqueue with SPARK_Mode is
   --  A queue whose logical order is its backing sequence order.
   --  Enqueue extends the queue in place and always terminates.
   --  @formal Element_Type The stored element type.
   pragma Unevaluated_Use_Of_Old (Allow);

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
   --  @param Queue Queue whose first stored element is the oldest.
   --  @return FIFO element sequence, with the oldest value at one-based
   --  position one.

   function Is_Valid (Queue : Verifiable_Queue) return Boolean is
     (Queue in Verifiable_Queue);
   --  Every backing sequence represents a valid queue.
   --  @param Queue Queue whose subtype membership always holds.
   --  @return True for every queue state, including the empty queue.
   --  </preamble>

   --  <helpers>
   --  </helpers>
   --  <proofs>
   --  </proofs>

   --  <spec>
   procedure Enqueue (Queue : in out Verifiable_Queue; Value : Element_Type)
     with Always_Terminates,
       Pre => Is_Valid (Queue),
       Post => Is_Valid (Queue)
         and then View (Queue) = Sequences.Add (View (Queue)'Old, Value);
   --  Append Value after the existing elements of Queue.
   --  @param Queue Queue whose first stored element is the oldest.
   --  @param Value Element appended at the logical tail after every existing
   --  element.
   --  </spec>
end Queue_Enqueue;

package body Queue_Enqueue with SPARK_Mode is
   --  <code>
   procedure Enqueue (Queue : in out Verifiable_Queue; Value : Element_Type) is
   begin
      raise Program_Error;
   end Enqueue;
   --  </code>
end Queue_Enqueue;
