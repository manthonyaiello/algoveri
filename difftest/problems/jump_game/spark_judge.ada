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
               begin
                  Result := Can_Jump (Nums);
                  if not Control then
                     Check_Contracts (Nums, Result);
                  end if;
                  Ada.Text_IO.Put_Line ("VERDICT " & Id & " true true");
               exception
                  when E : others =>
                     Ada.Text_IO.Put_Line ("VERDICT " & Id & " "
                       & Judge_IO.Failure (E, "jump_game.ads"));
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
