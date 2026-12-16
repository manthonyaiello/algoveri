with Knapsack_01;
package Candidate_State is
   Candidate : Knapsack_01.U64 := 0;
   --  Scalar returned by the original body.
   Supplied : Boolean := False;
   --  Whether the case provides its own witness.
   Selection : Knapsack_01.Selections.Sequence with Ghost;
   --  Supplied witness for a certificate comparison.
end Candidate_State;

with Knapsack_01; use Knapsack_01;
with Ada.Containers.Vectors;
with SPARK.Big_Integers; use SPARK.Big_Integers;
package Selection_States with Ghost is
   use type Selections.Sequence;
   type State is record
      Weight : Big_Integer;
      --  Mathematical total weight of the selected prefix.
      Value : Big_Integer;
      --  Mathematical total value of the selected prefix.
      Selected : Selections.Sequence;
      --  Boolean representative of this attainable pair.
   end record;
   --  Cached sums paired with their representative selection.
   package Lists is new Ada.Containers.Vectors
     (Index_Type => Positive, Element_Type => State);
   --  One representative selection per attainable weight/value pair.

   function Representatives (Weights, Values : Vectors.Vector) return Lists.Vector;
   --  Enumerate distinct attainable pairs with full-length Boolean representatives.

   procedure Check_Upper (Weights, Values : Vectors.Vector; Capacity : U64);
   --  Execute the original universal contract on every representative.
end Selection_States;

with SPARK.Big_Integers; use SPARK.Big_Integers;
package body Selection_States is
   function Representatives (Weights, Values : Vectors.Vector) return Lists.Vector is
      States : Lists.Vector;
      --  Representatives for the prefix already traversed.
   begin
      Lists.Append (States, State'(Weight => 0, Value => 0, Selected => Selections.Empty_Sequence));
      for I in 1 .. Vectors.Last_Index (Weights) loop
         declare
            Next_States : Lists.Vector;
            --  Distinct pairs for the prefix extended by one item.

            procedure Include (Item : State)
              with Pre => Item.Weight = Total_Weight (Item.Selected, Weights)
                and then Item.Value = Total_Value (Item.Selected, Values);
            --  Retain a selection unless its weight/value pair is already represented.

            procedure Include (Item : State) is
            begin
               for J in 1 .. Lists.Last_Index (Next_States) loop
                  if Lists.Element (Next_States, J).Weight = Item.Weight
                    and then Lists.Element (Next_States, J).Value = Item.Value
                  then
                     return;
                  end if;
               end loop;
               Lists.Append (Next_States, Item);
            end Include;
         begin
            for J in 1 .. Lists.Last_Index (States) loop
               declare
                  Previous : constant State := Lists.Element (States, J);
                  --  Pair and representative before considering this item.
               begin
                  Include (State'(Weight => Previous.Weight, Value => Previous.Value,
                    Selected => Selections.Add (Previous.Selected, False)));
                  Include (State'
                    (Weight => Previous.Weight + Value_Numbers.To_Big_Integer (Vectors.Element (Weights, I)),
                     Value => Previous.Value + Value_Numbers.To_Big_Integer (Vectors.Element (Values, I)),
                     Selected => Selections.Add (Previous.Selected, True)));
               end;
            end loop;
            States := Next_States;
         end;
      end loop;
      return States;
   end Representatives;

   procedure Check_Upper (Weights, Values : Vectors.Vector; Capacity : U64) is
      States : constant Lists.Vector := Representatives (Weights, Values);
      --  Complete attainable pairs at the full input length.
   begin
      for I in 1 .. Lists.Last_Index (States) loop
         Lemma_Upper_Bound (Weights, Values, Capacity, Lists.Element (States, I).Selected);
      end loop;
   end Check_Upper;
end Selection_States;

with Candidate_State;
with Judge_IO;
with Selection_States;
package body Knapsack_01 is
   function Solve (Weights, Values : Vectors.Vector; Capacity : U64) return U64 is
   begin
      Judge_IO.Entered := True;
      return Candidate_State.Candidate;
   end Solve;
   --  Return the candidate while executing the original input contract.

   function Witness_Selection
     (Weights, Values : Vectors.Vector; Capacity : U64) return Selections.Sequence is
      States : constant Selection_States.Lists.Vector :=
        Selection_States.Representatives (Weights, Values);
      --  Complete attainable pairs with representative selections.
   begin
      if Candidate_State.Supplied then
         return Candidate_State.Selection;
      end if;
      for I in 1 .. Selection_States.Lists.Last_Index (States) loop
         declare
            Selected : constant Selections.Sequence := Selection_States.Lists.Element (States, I).Selected;
            --  Candidate witness checked by the unchanged existential contract.
         begin
            if Is_Valid_Strategy (Selected, Weights, Capacity)
              and then Total_Value (Selected, Values)
                = Value_Numbers.To_Big_Integer (Candidate_State.Candidate)
            then
               return Selected;
            end if;
         end;
      end loop;
      return Selection_States.Lists.Element (States, 1).Selected;
   end Witness_Selection;
   --  Supply a matching witness when present, otherwise let the original Post reject it.

   procedure Lemma_Upper_Bound
     (Weights, Values : Vectors.Vector; Capacity : U64; Selected : Selections.Sequence) is
   begin
      null;
   end Lemma_Upper_Bound;
   --  Execute the original upper-bound contract for the supplied selection.
end Knapsack_01;

with Ada.Command_Line;
with Ada.Exceptions;
with Ada.Text_IO;
with Candidate_State;
with Judge_IO;
with Knapsack_01; use Knapsack_01;
with Selection_States;
with Certificate_Judge;
procedure Judge is
   function Read_Vector return Vectors.Vector;
   --  Decode one independently framed list of U64 values.

   function Read_Vector return Vectors.Vector is
      Size : constant Natural := Natural'Value (Ada.Text_IO.Get_Line);
      --  Number of elements to read.
      Result : Vectors.Vector;
      --  One-based input representation.
   begin
      for I in 1 .. Size loop
         Vectors.Append (Result, U64'Value (Ada.Text_IO.Get_Line));
      end loop;
      return Result;
   end Read_Vector;

   Control : constant Boolean := Ada.Command_Line.Argument_Count > 0
     and then Ada.Command_Line.Argument (1) = "control";
   --  Whether to retain only the original attainability clause.
begin
   Ada.Text_IO.Put_Line ("BOUNDS U64 " & U64'Image (U64'First) & " " & U64'Image (U64'Last));
   if not Ada.Text_IO.End_Of_File then
      declare
         Id : constant String := Ada.Text_IO.Get_Line;
         --  Stable case identifier.
         Mode : constant String := Ada.Text_IO.Get_Line;
         --  Scalar comparison or supplied-certificate control target.
         --  Stable case identifier.
      begin
         if Mode /= "scalar" then
            Certificate_Judge (Id, Mode, Control);
         else
         Judge_IO.Entered := False;
         begin
            declare
               Given : constant U64 := U64'Value (Ada.Text_IO.Get_Line);
               --  Candidate scalar output.
               Capacity : constant U64 := U64'Value (Ada.Text_IO.Get_Line);
               --  Input capacity.
               Weights : constant Vectors.Vector := Read_Vector;
               --  Input weights.
               Values : constant Vectors.Vector := Read_Vector;
               --  Input values.
               Result : U64;
               --  Output from the judge-side Solve body.
               Witness : Selections.Sequence with Ghost;
               --  Witness judged by the original existential Post.
            begin
               Candidate_State.Candidate := Given;
               begin
                  Result := Solve (Weights, Values, Capacity);
                  Witness := Witness_Selection (Weights, Values, Capacity);
                  if not Control then
                     Selection_States.Check_Upper (Weights, Values, Capacity);
                  end if;
                  Ada.Text_IO.Put_Line ("VERDICT " & Id & " true true");
               exception
                  when E : others =>
                     Ada.Text_IO.Put_Line
                       ("VERDICT " & Id & " " & Judge_IO.Failure (E, "knapsack_01.ads"));
               end;
            end;
         exception
            when E : others =>
               Ada.Text_IO.Put_Line ("VERDICT " & Id & " error " & Ada.Exceptions.Exception_Name (E));
         end;
         end if;
      end;
   end if;
end Judge;
--  Judge scalar candidates using the unchanged Solve, witness and upper-bound declarations.

with Ada.Exceptions;
with Ada.Text_IO;
with SPARK.Big_Integers; use SPARK.Big_Integers;
with Knapsack_01; use Knapsack_01;
with Candidate_State;
with Judge_IO;
procedure Certificate_Judge (Id, Target : String; Control : Boolean) is

   Kind : constant String := Ada.Text_IO.Get_Line;
   --  Witness attainment or competitor-bound comparison.
   function Read_Vector return Vectors.Vector is
      Count : constant Natural := Natural'Value (Ada.Text_IO.Get_Line);
      --  Number of supplied elements.
      Items : Vectors.Vector;
      --  One-based input values.
   begin
      for I in 1 .. Count loop
         Vectors.Append (Items, U64'Value (Ada.Text_IO.Get_Line));
      end loop;
      return Items;
   end Read_Vector;
   --  Decode an independently framed input vector.
   Candidate : constant U64 := U64'Value (Ada.Text_IO.Get_Line);
   --  Supplied scalar amount.
   Cap : constant U64 := U64'Value (Ada.Text_IO.Get_Line);
   --  Input capacity.
   W : constant Vectors.Vector := Read_Vector;
   --  Input weights.
   V : constant Vectors.Vector := Read_Vector;
   --  Input values.
   Count : constant Natural := Natural'Value (Ada.Text_IO.Get_Line);
   --  Number of supplied choices.
   Cert : Selections.Sequence with Ghost;
   --  Supplied Boolean selection.
   Result : U64;
   --  Scalar checked by the original input contract.
   procedure Weak_Certificate
     with Ghost, Post => Selections.Length (Cert) <= To_Big_Integer (Vectors.Last_Index (W)) and then
       (Target = "knapsack_01.length" or else Selections.Length (Cert) = To_Big_Integer
       (Vectors.Last_Index (W))) and then (Target = "knapsack_01.capacity" or else Total_Weight (Cert, W)
       <= Value_Numbers.To_Big_Integer (Cap)) and then (if Kind = "lemma" then (Target =
       "knapsack_01.upper_bound" or else Total_Value (Cert, V) <= Value_Numbers.To_Big_Integer
       (Candidate)) else (Target = "knapsack_01.attainment" or else Total_Value (Cert, V) =
       Value_Numbers.To_Big_Integer (Candidate)));
   --  Retain every certificate conjunct except the selected weakening.
   procedure Weak_Certificate is
   begin
      null;
   end Weak_Certificate;
   --  Execute the selected weakened certificate contract.

begin
   Judge_IO.Entered := False;
   for I in 1 .. Count loop
      Cert := Selections.Add (Cert, Boolean'Value (Ada.Text_IO.Get_Line));
   end loop;
   Candidate_State.Candidate := Candidate;
   Candidate_State.Supplied := True;
   Candidate_State.Selection := Cert;
   Result := Solve (W, V, Cap);
   if Control then
      Weak_Certificate;
   else
      if Kind = "lemma" then
         Lemma_Upper_Bound (W, V, Cap, Cert);
      else
         declare
            Checked : constant Selections.Sequence := Witness_Selection (W, V, Cap) with Ghost;
            --  Supplied selection checked by the original witness contract.
         begin
            null;
         end;
      end if;
   end if;
   Ada.Text_IO.Put_Line ("VERDICT " & Id & " true true");
exception
   when E : others =>
      Ada.Text_IO.Put_Line
        ("VERDICT " & Id & " " & Judge_IO.Failure
          (E, (if Control then "certificate_judge.adb" else "knapsack_01.ads")));
end Certificate_Judge;
--  Judge the supplied witness separately from the scalar existential.
--  @param Id Stable identifier for the supplied certificate.
--  @param Target Conjunct selected for the control weakening.
--  @param Control True selects the independently weakened certificate contract.
