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
   function Is_Valid (Stack : Verifiable_Stack) return Boolean is (True);
   --  Return whether Stack is valid; every backing sequence is valid.
   --  </preamble>

   --  <helpers>
   --  </helpers>
   --  <proofs>
   --  </proofs>

   --  <spec>
   function Push
     (Stack : Verifiable_Stack; Value : Element_Type) return Verifiable_Stack
     with Pre => Is_Valid (Stack),
       Post => Is_Valid (Push'Result)
         and then View (Push'Result) = Sequences.Add (View (Stack), Value);
   --  Return Stack with Value appended at the top.
   --  </spec>
end Stack_Push;

package body Stack_Push with SPARK_Mode is
   --  <code>
   function Push
     (Stack : Verifiable_Stack; Value : Element_Type) return Verifiable_Stack is
   begin
      raise Program_Error;
      return Stack;
   end Push;
   --  </code>
end Stack_Push;
