with SPARK.Containers.Functional.Infinite_Sequences;

generic
   type Element_Type is private;
package Stack_Push with SPARK_Mode is
   --  A stack with its top at the end of its backing sequence.
   --  @formal Element_Type The stored element type.

   --  <preamble>
   package Sequences is new SPARK.Containers.Functional.Infinite_Sequences
     (Element_Type => Element_Type);
   --  SPARKlib sequences of stored elements, indexed from one.
   use type Sequences.Sequence;
   type Verifiable_Stack is record
      Data : Sequences.Sequence;
      --  Elements ordered from bottom to top.
   end record;
   --  Stack state represented by its backing sequence.
   function View (Stack : Verifiable_Stack) return Sequences.Sequence is
     (Stack.Data);
   --  Return Stack's elements from bottom to top.
   --  @param Stack Stack whose last one-based sequence position is the logical
   --  top.
   --  @return Bottom-to-top sequence; its last element is the next one popped.
   function Is_Valid (Stack : Verifiable_Stack) return Boolean is
     (Stack in Verifiable_Stack);
   --  Return whether Stack is valid; every backing sequence is valid.
   --  @param Stack Stack whose subtype membership always holds.
   --  @return True for every backing sequence, including an empty one.
   --  </preamble>

   --  <helpers>
   --  </helpers>
   --  <proofs>
   --  </proofs>

   --  <spec>
   procedure Push
     (Stack : in out Verifiable_Stack; Value : Element_Type)
     with Always_Terminates,
       Pre => Is_Valid (Stack),
       Post => Is_Valid (Stack)
         and then View (Stack) = Sequences.Add (View (Stack'Old), Value);
   --  Append Value at the top of Stack.
   --  @param Stack Stack whose last one-based sequence position is the logical
   --  top.
   --  @param Value New top element appended after every existing element.
   --  </spec>
end Stack_Push;

package body Stack_Push with SPARK_Mode is
   --  <code>
   procedure Push
     (Stack : in out Verifiable_Stack; Value : Element_Type) is
   begin
      raise Program_Error;
   end Push;
   --  </code>
end Stack_Push;
