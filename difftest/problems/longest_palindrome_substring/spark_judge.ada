with Longest_Palindrome_Substring;
package Candidate_State is
   Candidate : Longest_Palindrome_Substring.Substring;
   --  Candidate range returned by the tested function.
end Candidate_State;
--  Share the candidate pair with the contract-only body.

with Candidate_State;
with Judge_IO;
package body Longest_Palindrome_Substring is
   function Longest_Palindromic_Substring (S : Vectors.Vector) return Substring is
   begin
      Judge_IO.Entered := True;
      return Candidate_State.Candidate;
   end Longest_Palindromic_Substring;
   --  Return the supplied candidate for the original contract to judge.
end Longest_Palindrome_Substring;

with Ada.Command_Line;
with Ada.Exceptions;
with Ada.Text_IO;
with Longest_Palindrome_Substring; use Longest_Palindrome_Substring;
with Candidate_State;
with Judge_IO;
procedure Judge is
   function Weak (S : Vectors.Vector) return Substring
     with Pre => Vectors.Last_Index (S) <= 1_000_000,
       Post => Is_Valid_Subrange (S, Weak'Result.Start, Weak'Result.Length)
         and then Is_Palindrome (S, Weak'Result.Start, Weak'Result.Length);
   --  Judge a valid palindromic range with unrestricted maximality.

   function Weak (S : Vectors.Vector) return Substring is
   begin
      Judge_IO.Entered := True;
      return Candidate_State.Candidate;
   end Weak;

   Control : constant Boolean := Ada.Command_Line.Argument_Count > 0
     and then Ada.Command_Line.Argument (1) = "control";
   --  Whether this action tests the weakened contract.
begin
   Ada.Text_IO.Put_Line
     ("BOUNDS Usize " & Usize'Image (Usize'First) & " " & Usize'Image (Usize'Last));
   if not Ada.Text_IO.End_Of_File then
      declare
         Id : constant String := Ada.Text_IO.Get_Line;
         --  Stable case identifier.
      begin
         Judge_IO.Entered := False;
         begin
            declare
               Start : constant Usize := Usize'Value (Ada.Text_IO.Get_Line);
               --  Candidate start offset.
               Length : constant Usize := Usize'Value (Ada.Text_IO.Get_Line);
               --  Candidate byte count.
               Mode : constant String := Ada.Text_IO.Get_Line;
               --  Explicit-array or repeated-byte encoding.
               Size : constant Natural := Natural'Value (Ada.Text_IO.Get_Line);
               --  Number of input bytes.
               S : Vectors.Vector;
               --  Input represented by one-based vector indices.
               Result : Substring;
               --  Range judged by the selected contract.
            begin
               if Mode = "R" then
                  declare
                     Value : constant U8 := U8'Value (Ada.Text_IO.Get_Line);
                     --  Byte repeated throughout the input.
                  begin
                     for I in 1 .. Size loop
                        Vectors.Append (S, Value);
                     end loop;
                  end;
               elsif Mode = "A" then
                  for I in 1 .. Size loop
                     Vectors.Append (S, U8'Value (Ada.Text_IO.Get_Line));
                  end loop;
               else
                  raise Constraint_Error;
               end if;
               Candidate_State.Candidate := (Start => Start, Length => Length);
               begin
                  if Control then
                     Result := Weak (S);
                  else
                     Result := Longest_Palindromic_Substring (S);
                  end if;
                  Ada.Text_IO.Put_Line ("VERDICT " & Id & " true true");
               exception
                  when E : others =>
                     Ada.Text_IO.Put_Line
                       ("VERDICT " & Id & " " & Judge_IO.Failure
                          (E, (if Control then "judge.adb"
                               else "longest_palindrome_substring.ads")));
               end;
            end;
         exception
            when E : others =>
               Ada.Text_IO.Put_Line ("VERDICT " & Id & " error "
                 & Ada.Exceptions.Exception_Name (E));
         end;
      end;
   end if;
end Judge;
--  Judge supplied ranges with the original or weakened substring contract.
