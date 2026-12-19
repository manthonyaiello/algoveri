with SPARK.Containers.Functional.Vectors;

generic
   type Element_Type is private;
   --  The queue's copyable element type.
package Queue_Dequeue with SPARK_Mode is
   --  Removal of the oldest element of a nonempty FIFO queue.
   --  @formal Element_Type The stored element type.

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
   --  @param Q Queue whose first stored element is the oldest.
   --  @return FIFO element sequence, with the oldest value at one-based
   --  position one.
   function Is_Valid (Q : Verifiable_Queue) return Boolean is
     (Q in Verifiable_Queue);
   --  Return the queue's unconditional validity predicate.
   --  @param Q Queue whose subtype membership always holds.
   --  @return True for every queue state, including the empty queue.
   --  </preamble>

   --  <helpers>
   --  </helpers>
   --  <proofs>
   --  </proofs>

   --  <spec>
   procedure Dequeue (Q : in out Verifiable_Queue; Value : out Element_Type)
     with Always_Terminates,
       Pre => Is_Valid (Q) and then Vectors.Last (View (Q)) > 0,
       Post => Is_Valid (Q)
         and then Value = Vectors.Get (View (Q'Old), 1)
         and then Vectors.Last (View (Q)) = Vectors.Last (View (Q'Old)) - 1
         and then
           (for all I in Index range 1 .. Vectors.Last (View (Q)) =>
              Vectors.Get (View (Q), I) = Vectors.Get (View (Q'Old), I + 1));
   --  Remove the first value, preserving the order of the remaining elements.
   --  @param Q The nonempty queue, updated to contain its remaining elements.
   --  @param Value The removed first element.
   --  </spec>
end Queue_Dequeue;

package body Queue_Dequeue with SPARK_Mode is
   --  <code>
   procedure Dequeue (Q : in out Verifiable_Queue; Value : out Element_Type) is
   begin
      raise Program_Error;
   end Dequeue;
   --  </code>
end Queue_Dequeue;
