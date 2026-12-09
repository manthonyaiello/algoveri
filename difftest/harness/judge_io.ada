with Ada.Exceptions;
package Judge_IO is
   Candidate : Natural := 0;
   --  Candidate returned by the contract-only body.
   Entered : Boolean := False;
   --  Whether the tested subprogram body was entered.
   function Failure (E : Ada.Exceptions.Exception_Occurrence;
                     Unit_Name : String) return String;
   --  Classify a contract failure attributed to the expected source unit.
end Judge_IO;
--  Share candidate state and attributed assertion results with contract judges.

with Ada.Assertions;
with Ada.Strings.Fixed;
package body Judge_IO is
   use type Ada.Exceptions.Exception_Id;
   function Failure (E : Ada.Exceptions.Exception_Occurrence;
                     Unit_Name : String) return String is
      Message : constant String := Ada.Exceptions.Exception_Message (E);
      --  Compiler-provided assertion attribution.
   begin
      if Ada.Exceptions.Exception_Identity (E) = Ada.Assertions.Assertion_Error'Identity
        and then Ada.Strings.Fixed.Index (Message, Unit_Name & ":") > 0
      then
         if not Entered and then
           Ada.Strings.Fixed.Index (Message, "failed precondition") > 0
         then
            return "false null";
         elsif Entered and then
           Ada.Strings.Fixed.Index (Message, "failed postcondition") > 0
         then
            return "true false";
         end if;
      end if;
      Ada.Exceptions.Reraise_Occurrence (E);
   end Failure;
end Judge_IO;
