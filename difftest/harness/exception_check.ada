with Ada.Text_IO;
with Judge_IO;
procedure Exception_Check is
begin
   Ada.Text_IO.Put_Line ("VERDICT check-before true true");
   begin
      raise Program_Error;
   exception
      when E : others =>
         Ada.Text_IO.Put_Line
           ("VERDICT check-exception " & Judge_IO.Failure (E, "exception_check.adb"));
   end;
   Ada.Text_IO.Put_Line ("VERDICT check-after true true");
end Exception_Check;
--  Execute the shared non-contract exception classifier between successful decisions.
