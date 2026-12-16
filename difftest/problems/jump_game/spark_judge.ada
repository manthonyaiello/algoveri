with Jump_Game;
package Candidate_State is
   Value : Boolean := False;
   --  Candidate returned by the judge-side body.
   Path_Value : Jump_Game.Paths.Sequence with Ghost;
   --  Enumerated witness returned by the judge-side body.
end Candidate_State;
--  Share the candidate and finite path certificate with the judge-side bodies.

with Candidate_State;
with Judge_IO;
package body Jump_Game is
   function Can_Jump (Nums : Vectors.Vector) return Boolean is
   begin
      Judge_IO.Entered := True;
      return Candidate_State.Value;
   end Can_Jump;
   --  Return the candidate after the original input contract is checked.

   function Witness_Path (Nums : Vectors.Vector) return Paths.Sequence is
   begin
      return Candidate_State.Path_Value;
   end Witness_Path;
   --  Return the enumerated certificate for the original witness postcondition.

   procedure Lemma_Reachable (Nums : Vectors.Vector; Path : Paths.Sequence) is
   begin
      null;
   end Lemma_Reachable;
   --  Subject each valid path to the original reachability postcondition.
end Jump_Game;

with Ada.Command_Line;
with Ada.Exceptions;
with Ada.Text_IO;
with Candidate_State;
with Jump_Game; use Jump_Game;
with Judge_IO;
with SPARK.Big_Integers; use SPARK.Big_Integers;
procedure Judge is
   procedure Check_Certificate (Nums : Vectors.Vector; Omit : String)
     with Ghost,
       Post => Paths.Length (Candidate_State.Path_Value) > 0
         and then (Omit = "start" or else Paths.Get (Candidate_State.Path_Value, 1) = 0)
         and then (Omit = "end" or else Paths.Get
           (Candidate_State.Path_Value, Paths.Last (Candidate_State.Path_Value))
             = To_Big_Integer (Vectors.Last_Index (Nums)) - 1)
         and then (for all I in Candidate_State.Path_Value =>
           Paths.Get (Candidate_State.Path_Value, I) >= 0
           and then Paths.Get (Candidate_State.Path_Value, I)
             < To_Big_Integer (Vectors.Last_Index (Nums)))
         and then (for all I in Candidate_State.Path_Value =>
           (if I < Paths.Last (Candidate_State.Path_Value) then
              (Omit = "strict" or else Paths.Get (Candidate_State.Path_Value, I + 1)
                > Paths.Get (Candidate_State.Path_Value, I))
              and then (Omit = "jump" or else Paths.Get (Candidate_State.Path_Value, I + 1)
                <= Paths.Get (Candidate_State.Path_Value, I) + Numbers.To_Big_Integer
                  (Vectors.Element (Nums, To_Integer (Paths.Get (Candidate_State.Path_Value, I)) + 1)))));
   --  Retain every original path clause except the selected weakening.
   --  @param Nums Original maximum forward jump lengths.
   --  @param Omit Single start, end, strictness or jump-limit conjunct omitted.

   procedure Check_Certificate (Nums : Vectors.Vector; Omit : String) is
   begin
      null;
   end Check_Certificate;
   --  Execute the weakened supplied-path postcondition.

   Control : constant Boolean := Ada.Command_Line.Argument_Count > 0
     and then Ada.Command_Line.Argument (1) = "control";
   --  Whether to omit the reachability obligations.

   procedure Check_Contracts (Nums : Vectors.Vector; Result : Boolean) with Ghost;
   --  Execute the existential witness and universal path obligations.

   procedure Check_Contracts (Nums : Vectors.Vector; Result : Boolean) is
      Size : constant Natural := Vectors.Last_Index (Nums);
      --  Number of possible path vertices.
      Found : Boolean := False;
      --  Whether an enumerated path satisfies the original predicate.
      Witness : Paths.Sequence := Paths.Empty_Sequence;
      --  Witness selected from the finite enumeration.
   begin
      for Mask in 0 .. 2 ** Size - 1 loop
         declare
            Path : Paths.Sequence := Paths.Empty_Sequence;
            --  Increasing subsequence selected by this bit mask.
         begin
            for I in 0 .. Size - 1 loop
               if (Mask / 2 ** I) mod 2 = 1 then
                  Path := Paths.Add (Path, To_Big_Integer (I));
               end if;
            end loop;
            if Is_Valid_Jump_Path (Path, Nums) then
               if not Found then
                  Found := True;
                  Witness := Path;
               end if;
               if not Result then
                  Lemma_Reachable (Nums, Path);
               end if;
            end if;
         end;
      end loop;
      if Result then
         Candidate_State.Path_Value := Witness;
         declare
            Checked_Path : constant Paths.Sequence := Witness_Path (Nums);
            --  Calling the original function executes its postcondition.
         begin
            null;
         end;
      end if;
   end Check_Contracts;
begin
   Ada.Text_IO.Put_Line
     ("BOUNDS U64 " & U64'Image (U64'First) & " " & U64'Image (U64'Last));
   if not Ada.Text_IO.End_Of_File then
      declare
         Id : constant String := Ada.Text_IO.Get_Line;
         --  Stable case identifier.
         Mode : constant String := Ada.Text_IO.Get_Line;
         --  Scalar comparison or omitted certificate conjunct.
      begin
         Judge_IO.Entered := False;
         begin
            declare
               Given : constant Boolean := Boolean'Value (Ada.Text_IO.Get_Line);
               --  Candidate reachability result.
               Size : constant Natural := Natural'Value (Ada.Text_IO.Get_Line);
               --  Number of input values.
               Nums : Vectors.Vector;
               --  One-based input storage.
               Result : Boolean;
               --  Result of the original candidate-returning function.
            begin
               for I in 1 .. Size loop
                  Vectors.Append (Nums, U64'Value (Ada.Text_IO.Get_Line));
               end loop;
               Candidate_State.Value := Given;
               declare
                  Path_Length : constant Natural := Natural'Value (Ada.Text_IO.Get_Line);
                  --  Number of supplied mathematical positions.
               begin
                  Candidate_State.Path_Value := Paths.Empty_Sequence;
                  for I in 1 .. Path_Length loop
                     declare
                        Position : constant Big_Integer := From_String (Ada.Text_IO.Get_Line);
                        --  Mathematical path position preserving every supplied value.
                     begin
                        Candidate_State.Path_Value := Paths.Add (Candidate_State.Path_Value, Position);
                     end;
                  end loop;
               end;
               begin
                  Result := Can_Jump (Nums);
                  if Mode = "scalar" then
                     if not Control then
                        Check_Contracts (Nums, Result);
                     end if;
                  elsif Mode = "direct" then
                     if Result then
                        declare
                           Checked : constant Paths.Sequence := Witness_Path (Nums) with Ghost;
                           --  Original witness contract for the added accepting length boundary.
                        begin
                           null;
                        end;
                     else
                        Lemma_Reachable (Nums, Candidate_State.Path_Value);
                     end if;
                  elsif Control then
                     Check_Certificate (Nums, Mode);
                  else
                     declare
                        Checked : constant Paths.Sequence := Witness_Path (Nums) with Ghost;
                        --  Supplied path checked against every original witness clause.
                     begin
                        null;
                     end;
                  end if;
                  Ada.Text_IO.Put_Line ("VERDICT " & Id & " true true");
               exception
                  when E : others =>
                     Ada.Text_IO.Put_Line ("VERDICT " & Id & " "
                       & Judge_IO.Failure (E, (if Control and then Mode /= "scalar"
                            and then Mode /= "direct" then "judge.adb" else "jump_game.ads")));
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
--  Judge the original Skolem contracts or their weakened control.
