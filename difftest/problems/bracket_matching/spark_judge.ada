with Judge_IO;
package body Bracket_Matching is
   function Bracket_Match (S : Vectors.Vector) return Boolean is
   begin
      Judge_IO.Entered := True;
      return Judge_IO.Candidate = 1;
   end Bracket_Match;
end Bracket_Matching;

with Ada.Command_Line;
with Ada.Exceptions;
with Ada.Text_IO;
with Bracket_Matching; use Bracket_Matching;
with Judge_IO;
with SPARK.Big_Integers; use SPARK.Big_Integers;
procedure Judge is
   function Weak (S : Vectors.Vector) return Boolean
     with Pre => Vectors.Last_Index (S) <= 1_000_000,
       Post => Weak'Result = (Total_Weight (S, Vectors.Last_Index (S)) = 0);
   --  Judge zero final balance with the original input bound.

   function Weak (S : Vectors.Vector) return Boolean is
   begin
      Judge_IO.Entered := True;
      return Judge_IO.Candidate = 1;
   end Weak;

   Control : constant Boolean := Ada.Command_Line.Argument_Count > 0
     and then Ada.Command_Line.Argument (1) = "control";
   --  Whether to execute the weakened contract.
begin
   Ada.Text_IO.Put_Line
     ("BOUNDS U8 " & U8'Image (U8'First) & " " & U8'Image (U8'Last)
      & " Natural " & Natural'Image (Natural'First) & " " & Natural'Image (Natural'Last));
   if not Ada.Text_IO.End_Of_File then
      declare
         Id : constant String := Ada.Text_IO.Get_Line;
         --  Stable candidate identifier.
      begin
         Judge_IO.Entered := False;
         begin
            declare
               Given : constant Boolean := Boolean'Value (Ada.Text_IO.Get_Line);
               --  Candidate Boolean returned by the judge body.
               Size : constant Natural := Natural'Value (Ada.Text_IO.Get_Line);
               --  Number of explicitly encoded bytes.
               Zeros : constant Natural := Natural'Value (Ada.Text_IO.Get_Line);
               --  Number of trailing neutral bytes.
               S : Vectors.Vector :=
                 (if Size = 0 then Vectors.To_Vector (0, Vectors.Capacity_Range (Zeros))
                  else Vectors.Empty_Vector);
               --  Full one-based byte sequence.
               Result : Boolean;
               --  Contract-checked candidate result.
            begin
               for I in 1 .. Size loop
                  Vectors.Append (S, U8'Value (Ada.Text_IO.Get_Line));
               end loop;
               if Size > 0 then
                  Vectors.Append (S, 0, Vectors.Capacity_Range (Zeros));
               end if;
               Judge_IO.Candidate := Boolean'Pos (Given);
               declare
                  task Evaluation
                    with Storage_Size =>
                      (if Size + Zeros >= 1_000_000 then 1_073_741_824 else 1_048_576);
                  --  Execute recursive contract models with space for every input byte.

                  task body Evaluation is
                  begin
                     Result := (if Control then Weak (S) else Bracket_Match (S));
                     Ada.Text_IO.Put_Line ("VERDICT " & Id & " true true");
                  exception
                     when E : others =>
                        Ada.Text_IO.Put_Line
                          ("VERDICT " & Id & " " & Judge_IO.Failure
                             (E, (if Control then "judge.adb" else "bracket_matching.ads")));
                  end Evaluation;
               begin
                  null;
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
--  Judge complete byte sequences against original or weakened matching contracts.
