package Stack_Push_Elements with SPARK_Mode is
   --  Opaque elements for parametric verification.

   type Element is private;
   --  An element whose representation is hidden from proof.
private
   pragma SPARK_Mode (Off);
   type Element is new Integer;
   --  Executable representation of an opaque element.
end Stack_Push_Elements;

with Stack_Push;
with Stack_Push_Elements;
package Stack_Push_Verification with SPARK_Mode is
   --  Fixed verification instance of the generic problem.
   package Instance is new Stack_Push (Stack_Push_Elements.Element);
   --  Analyze the generic body with opaque elements.
end Stack_Push_Verification;
