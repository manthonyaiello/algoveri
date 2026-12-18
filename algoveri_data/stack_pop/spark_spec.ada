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
   --  @param Stack Stack whose last one-based sequence position is the logical
   --  top.
   --  @return Bottom-to-top sequence; its last element is the next one popped.
   function Is_Valid (Stack : Verifiable_Stack) return Boolean is
     (Stack in Verifiable_Stack);
   --  Return the unconditional validity predicate of a vector-backed stack.
   --  @param Stack Stack whose subtype membership always holds.
   --  @return True for every backing sequence, including an empty one.
   --  </preamble>

   --  <helpers>
   --  </helpers>
   --  <proofs>
   --  </proofs>

   --  <spec>
   procedure Pop (Stack : in out Verifiable_Stack; Value : out Element_Type)
     with Always_Terminates,
       Pre => Is_Valid (Stack) and then Sequences.Length (View (Stack)) > 0,
       Post => Is_Valid (Stack)
         and then Value = Sequences.Get
           (View (Stack'Old), Sequences.Last (View (Stack'Old)))
         and then View (Stack) = Sequences.Remove
           (View (Stack'Old), Sequences.Last (View (Stack'Old)));
   --  Remove the top of Stack and return the removed element in Value.
   --  @param Stack Stack whose last one-based sequence position is the logical
   --  top.
   --  @param Value Old top element removed from the last logical position.
   --  </spec>
end Stack_Pop;

package body Stack_Pop with SPARK_Mode is
   --  <code>
   procedure Pop (Stack : in out Verifiable_Stack; Value : out Element_Type) is
   begin
      raise Program_Error;
   end Pop;
   --  </code>
end Stack_Pop;
