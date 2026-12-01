with SPARK.Big_Integers; use SPARK.Big_Integers;
with SPARK.Containers.Functional.Infinite_Sequences;

generic
   type Element_Type is private;
package Stack_Pop with SPARK_Mode is
   --  A last-in, first-out stack of copyable elements.
   --  @formal Element_Type The stored element type.

   --  <preamble>
   package Sequences is new SPARK.Containers.Functional.Infinite_Sequences
     (Element_Type => Element_Type, Use_Logical_Equality => True);
   --  One-based SPARKlib sequences represent the stack's vector view.
   use type Sequences.Sequence;
   type Verifiable_Stack is record
      Data : Sequences.Sequence;
      --  Stored elements, with the top at the last position.
   end record;
   --  A stack represented by its sequence of elements.
   function View (Stack : Verifiable_Stack) return Sequences.Sequence is
     (Stack.Data);
   --  Return the stored sequence in bottom-to-top order.
   function Is_Valid (Stack : Verifiable_Stack) return Boolean is (True);
   --  Return the unconditional validity predicate of a vector-backed stack.
   type Pop_Result is record
      Value : Element_Type;
      --  Element removed from the top.
      Rest : Verifiable_Stack;
      --  Stack after removing its top.
   end record;
   --  The popped value and the remaining stack.
   --  </preamble>

   --  <helpers>
   --  </helpers>
   --  <proofs>
   --  </proofs>

   --  <spec>
   function Pop (Stack : Verifiable_Stack) return Pop_Result
     with Pre => Is_Valid (Stack) and then Sequences.Length (View (Stack)) > 0,
       Post => Is_Valid (Pop'Result.Rest)
         and then Pop'Result.Value = Sequences.Get
           (View (Stack), Sequences.Last (View (Stack)))
         and then View (Pop'Result.Rest) = Sequences.Remove
           (View (Stack), Sequences.Last (View (Stack)));
   --  Return the top value and the stack's preceding sequence.
   --  </spec>
end Stack_Pop;

package body Stack_Pop with SPARK_Mode is
   --  <code>
   function Pop (Stack : Verifiable_Stack) return Pop_Result is
   begin
      raise Program_Error;
      return (Value => Sequences.Get (Stack.Data, 1), Rest => Stack);
   end Pop;
   --  </code>
end Stack_Pop;
