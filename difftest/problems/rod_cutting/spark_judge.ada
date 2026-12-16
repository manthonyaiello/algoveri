with Rod_Cutting;
package Candidate_State is
   Candidate : Rod_Cutting.U64 := 0;
   --  Revenue returned by the judge-side function.
   Chosen : Rod_Cutting.Cuts.Sequence with Ghost;
   --  Candidate strategy supplied to the existential contract.
end Candidate_State;

with Candidate_State;
with Judge_IO;
package body Rod_Cutting is
   function Rod_Cutting (N : Usize; Prices : Price_Vectors.Vector) return U64 is
   begin
      Judge_IO.Entered := True;
      return Candidate_State.Candidate;
   end Rod_Cutting;
   --  Return the case's candidate revenue.

   function Witness_Cuts
     (N : Usize; Prices : Price_Vectors.Vector) return Cuts.Sequence is
   begin
      return Candidate_State.Chosen;
   end Witness_Cuts;
   --  Return the case's candidate attainment strategy.

   procedure Lemma_Upper_Bound
     (N : Usize; Prices : Price_Vectors.Vector; Pieces : Cuts.Sequence) is
   begin
      null;
   end Lemma_Upper_Bound;
   --  Execute the original upper-bound postcondition on the supplied strategy.
end Rod_Cutting;

with Ada.Command_Line;
with Ada.Exceptions;
with Ada.Text_IO;
with SPARK.Big_Integers; use SPARK.Big_Integers;
with Rod_Cutting; use Rod_Cutting;
with Candidate_State;
with Judge_IO;
with Certificate_Judge;
procedure Judge is
   Control : constant Boolean := Ada.Command_Line.Argument_Count > 0
     and then Ada.Command_Line.Argument (1) = "control";
   --  Whether to omit the universal upper-bound checks.

   procedure Prepare_Witness (Values : Price_Vectors.Vector) with Ghost;
   --  Convert the wire strategy to the original mathematical sequence type.

   procedure Prepare_Witness (Values : Price_Vectors.Vector) is
   begin
      Candidate_State.Chosen := Cuts.Empty_Sequence;
      for I in 1 .. Price_Vectors.Last_Index (Values) loop
         Candidate_State.Chosen := Cuts.Add
           (Candidate_State.Chosen, Numbers.To_Big_Integer (Price_Vectors.Element (Values, I)));
      end loop;
   end Prepare_Witness;

   function Weak_Witness
     (N : Usize; Prices : Price_Vectors.Vector) return Cuts.Sequence
     with Ghost,
       Post => Is_Valid_Strategy
         (Weak_Witness'Result, Numbers.To_Big_Integer (N), Prices)
         and then Calculate_Revenue (Weak_Witness'Result, Prices)
           = Numbers.To_Big_Integer (Candidate_State.Candidate);
   --  Retain attainment while permitting a suboptimal revenue.

   function Weak_Witness
     (N : Usize; Prices : Price_Vectors.Vector) return Cuts.Sequence is
   begin
      return Candidate_State.Chosen;
   end Weak_Witness;

   procedure Check_Strategies (N : Usize; Prices : Price_Vectors.Vector) with Ghost;
   --  Execute the original contracts over every positive composition of N.

   procedure Check_Strategies (N : Usize; Prices : Price_Vectors.Vector) is
      procedure Explore (Remaining : Natural; Pieces : Cuts.Sequence);
      --  Extend a positive prefix until its piece lengths sum to N.

      procedure Explore (Remaining : Natural; Pieces : Cuts.Sequence) is
      begin
         if Remaining = 0 then
            if Is_Valid_Strategy (Pieces, Numbers.To_Big_Integer (N), Prices) then
               Lemma_Upper_Bound (N, Prices, Pieces);
            end if;
         else
            for Piece in 1 .. Remaining loop
               Explore (Remaining - Piece, Cuts.Add (Pieces, To_Big_Integer (Piece)));
            end loop;
         end if;
      end Explore;

      Witness : Cuts.Sequence;
      --  Result observed through the attainment postcondition.
   begin
      if Control then
         Witness := Weak_Witness (N, Prices);
      else
         Explore (Natural (N), Cuts.Empty_Sequence);
         Witness := Witness_Cuts (N, Prices);
      end if;
   end Check_Strategies;
begin
   Ada.Text_IO.Put_Line
     ("BOUNDS U64 " & U64'Image (U64'First) & " " & U64'Image (U64'Last));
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
               --  Candidate revenue.
               N : constant Usize := Usize'Value (Ada.Text_IO.Get_Line);
               --  Requested rod length.
               Size : constant Natural := Natural'Value (Ada.Text_IO.Get_Line);
               --  Number of supplied prices.
               Prices : Price_Vectors.Vector;
               --  Original one-based price representation.
               Pieces : Price_Vectors.Vector;
               --  Candidate attainment strategy from the wire adapter.
               Result : U64;
               --  Candidate returned by the original declaration.
            begin
               for I in 1 .. Size loop
                  Price_Vectors.Append (Prices, U64'Value (Ada.Text_IO.Get_Line));
               end loop;
               declare
                  Count : constant Natural := Natural'Value (Ada.Text_IO.Get_Line);
                  --  Number of pieces in the supplied strategy.
               begin
                  for I in 1 .. Count loop
                     Price_Vectors.Append (Pieces, U64'Value (Ada.Text_IO.Get_Line));
                  end loop;
               end;
               Candidate_State.Candidate := Given;
               Prepare_Witness (Pieces);
               begin
                  Result := Rod_Cutting.Rod_Cutting (N, Prices);
                  Check_Strategies (N, Prices);
                  Ada.Text_IO.Put_Line ("VERDICT " & Id & " true true");
               exception
                  when E : others =>
                     Ada.Text_IO.Put_Line
                       ("VERDICT " & Id & " " & Judge_IO.Failure
                         (E, (if Control and then Judge_IO.Entered
                              then "judge.adb" else "rod_cutting.ads")));
               end;
            end;
         exception
            when E : others =>
               Ada.Text_IO.Put_Line ("VERDICT " & Id & " error "
                 & Ada.Exceptions.Exception_Name (E));
         end;
         end if;
      end;
   end if;
end Judge;
--  Judge candidate revenues using the original Skolem contracts and a weakened control.

with Ada.Exceptions;
with Ada.Text_IO;
with SPARK.Big_Integers; use SPARK.Big_Integers;
with Rod_Cutting; use Rod_Cutting;
with Candidate_State;
with Judge_IO;
procedure Certificate_Judge (Id, Target : String; Control : Boolean) is

   Kind : constant String := Ada.Text_IO.Get_Line;
   --  Witness attainment or competitor-bound comparison.
   Candidate : constant U64 := U64'Value (Ada.Text_IO.Get_Line);
   --  Supplied revenue.
   N : constant Usize := Usize'Value (Ada.Text_IO.Get_Line);
   --  Requested rod length.
   Size : constant Natural := Natural'Value (Ada.Text_IO.Get_Line);
   --  Number of supplied prices.
   Prices : Price_Vectors.Vector;
   --  Original price sequence.
   Cert : Cuts.Sequence with Ghost;
   --  Supplied piece lengths.
   Result : U64;
   --  Scalar checked by the original input contract.
   procedure Weak_Certificate
     with Ghost, Post => (Target = "rod_cutting.positive" or else (for all I in Cert => Cuts.Get (Cert,
       I) > 0)) and then (for all I in Cert => Cuts.Get (Cert, I) - 1 < To_Big_Integer
       (Price_Vectors.Last_Index (Prices))) and then (Target = "rod_cutting.sum" or else Sum_Lengths
       (Cert) = Numbers.To_Big_Integer (N)) and then (if Kind = "lemma" then (Target =
       "rod_cutting.upper_bound" or else Calculate_Revenue (Cert, Prices) <= Numbers.To_Big_Integer
       (Candidate)) else (Target = "rod_cutting.attainment" or else Calculate_Revenue (Cert, Prices) =
       Numbers.To_Big_Integer (Candidate)));
   --  Retain every certificate conjunct except the selected weakening.
   procedure Weak_Certificate is
   begin
      null;
   end Weak_Certificate;
   --  Execute the selected weakened certificate contract.

begin
   Judge_IO.Entered := False;
   for I in 1 .. Size loop
      Price_Vectors.Append (Prices, U64'Value (Ada.Text_IO.Get_Line));
   end loop;
   declare
      Count : constant Natural := Natural'Value (Ada.Text_IO.Get_Line);
      --  Number of supplied pieces.
   begin
      for I in 1 .. Count loop
         Cert := Cuts.Add (Cert, From_String (Ada.Text_IO.Get_Line));
      end loop;
   end;
   Candidate_State.Candidate := Candidate;
   Candidate_State.Chosen := Cert;
   Result := Rod_Cutting.Rod_Cutting (N, Prices);
   if Control then
      Weak_Certificate;
   else
      if Kind = "lemma" then
         Lemma_Upper_Bound (N, Prices, Cert);
      else
         declare
            Checked : constant Cuts.Sequence := Witness_Cuts (N, Prices) with Ghost;
            --  Supplied strategy checked by the original witness contract.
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
          (E, (if Control then "certificate_judge.adb" else "rod_cutting.ads")));
end Certificate_Judge;
--  Judge the supplied witness separately from the scalar existential.
--  @param Id Stable identifier for the supplied certificate.
--  @param Target Conjunct selected for the control weakening.
--  @param Control True selects the independently weakened certificate contract.
