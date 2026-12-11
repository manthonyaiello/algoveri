with Push_Relabel;
package Candidate_State is
   Candidate : Push_Relabel.I64 := 0;
   --  Proposed scalar result.
   Witness : Push_Relabel.Flow_Map := Push_Relabel.Flow_Maps.Empty_Map
     with Ghost => SPARKlib_Full;
   --  An enumerated flow attaining the proposed result when one exists.
end Candidate_State;
--  Transfer the scalar candidate and its existential witness to the contract.

with Candidate_State;
with Judge_IO;
package body Push_Relabel is
   function Max_Flow_Value
     (Graph : Capacity_Graph; S, T : Usize) return I64 is
   begin
      Judge_IO.Entered := True;
      return Candidate_State.Candidate;
   end Max_Flow_Value;
   --  Return the case's proposed scalar result.

   function Witness_Flow
     (Graph : Capacity_Graph; S, T : Usize) return Flow_Map is
   begin
      Judge_IO.Entered := True;
      return Candidate_State.Witness;
   end Witness_Flow;
   --  Return the independently enumerated candidate witness.

   procedure Lemma_No_Larger_Flow
     (Graph : Capacity_Graph; S, T : Usize; Other : Flow_Map) is
   begin
      Judge_IO.Entered := True;
   end Lemma_No_Larger_Flow;
   --  Let the original postcondition judge this competing flow.
end Push_Relabel;

with Ada.Command_Line;
with Ada.Exceptions;
with Ada.Text_IO;
with Push_Relabel; use Push_Relabel;
with Candidate_State;
with Judge_IO;
with SPARK.Big_Integers; use SPARK.Big_Integers;
procedure Judge is
   Control : constant Boolean := Ada.Command_Line.Argument_Count > 0
     and then Ada.Command_Line.Argument (1) = "control";
   --  Select attainment alone as the weakened output predicate.

   procedure Enumerate
     (Graph : Capacity_Graph; S, T : Usize; U, I : Positive;
      F : Flow_Map; Check_Maximum : Boolean)
     with Ghost => SPARKlib_Full;
   --  Enumerate bounded edge assignments, filtering with original validity.

   procedure Enumerate
     (Graph : Capacity_Graph; S, T : Usize; U, I : Positive;
      F : Flow_Map; Check_Maximum : Boolean) is
   begin
      if U > Size (Graph) then
         if Is_Valid_Flow (Graph, F, Natural (S), Natural (T)) then
            if Check_Maximum then
               Lemma_No_Larger_Flow (Graph, S, T, F);
            elsif Flow_Val (Graph, F, Natural (S)) =
              Amounts.To_Big_Integer (Candidate_State.Candidate)
            then
               Candidate_State.Witness := F;
            end if;
         end if;
      elsif I > Out_Degree (Graph, U) then
         Enumerate (Graph, S, T, U + 1, 1, F, Check_Maximum);
      else
         declare
            E : constant Edge := Edge_At (Graph, U, I);
            --  Coordinate whose nonnegative capacity bounds this branch.
            Key : constant Edge_Key :=
              (To_Big_Integer (U - 1), Vertex_Numbers.To_Big_Integer (E.Target));
            --  Mathematical key of the stored edge.
         begin
            for Amount in I64 range 0 .. E.Capacity loop
               Enumerate
                 (Graph, S, T, U, I + 1,
                  Flow_Maps.Add (F, Key, Amounts.To_Big_Integer (Amount)), Check_Maximum);
            end loop;
         end;
      end if;
   end Enumerate;

begin
   Ada.Text_IO.Put_Line
     ("BOUNDS Usize " & Usize'Image (Usize'First) & " " & Usize'Image (Usize'Last)
      & " I64 " & I64'Image (I64'First) & " " & I64'Image (I64'Last));
   if not Ada.Text_IO.End_Of_File then
      declare
         Id : constant String := Ada.Text_IO.Get_Line;
         --  Stable case identifier.
      begin
         Judge_IO.Entered := False;
         begin
            declare
               S : constant Usize := Usize'Value (Ada.Text_IO.Get_Line);
               --  Source vertex.
               T : constant Usize := Usize'Value (Ada.Text_IO.Get_Line);
               --  Sink vertex.
               Candidate : constant I64 := I64'Value (Ada.Text_IO.Get_Line);
               --  Proposed maximum-flow value.
               N : constant Natural := Natural'Value (Ada.Text_IO.Get_Line);
               --  Number of adjacency rows.
               Graph : Capacity_Graph;
               --  Original input including duplicate targets and malformed endpoints.
            begin
               for U in 1 .. N loop
                  declare
                     Count : constant Natural := Natural'Value (Ada.Text_IO.Get_Line);
                     --  Number of entries in this row.
                     Row : Edges.Vector;
                     --  Outgoing edges in their encoded order.
                  begin
                     for I in 1 .. Count loop
                        declare
                           V : constant Usize := Usize'Value (Ada.Text_IO.Get_Line);
                           --  Target of the next stored edge.
                           C : constant I64 := I64'Value (Ada.Text_IO.Get_Line);
                           --  Capacity of the next stored edge.
                        begin
                           Edges.Append (Row, (V, C));
                        end;
                     end loop;
                     Adjacencies.Append (Graph.Adj, Row);
                  end;
               end loop;
               Candidate_State.Candidate := Candidate;
               begin
                  declare
                     Observed : constant I64 := Max_Flow_Value (Graph, S, T);
                     --  Evaluate the unchanged input contract before enumeration.
                  begin
                     Candidate_State.Witness := Flow_Maps.Empty_Map;
                     Enumerate (Graph, S, T, 1, 1, Flow_Maps.Empty_Map, False);
                     declare
                        F : constant Flow_Map := Witness_Flow (Graph, S, T)
                          with Ghost => SPARKlib_Full;
                        --  Execute the original attainment postcondition.
                     begin
                        if not Control then
                           Enumerate (Graph, S, T, 1, 1, Flow_Maps.Empty_Map, True);
                        end if;
                     end;
                     Ada.Text_IO.Put_Line ("VERDICT " & Id & " true true");
                  end;
               exception
                  when E : others =>
                     Ada.Text_IO.Put_Line
                       ("VERDICT " & Id & " " & Judge_IO.Failure (E, "push_relabel.ads"));
               end;
            end;
         exception
            when E : others =>
               Ada.Text_IO.Put_Line
                 ("VERDICT " & Id & " error " & Ada.Exceptions.Exception_Name (E));
         end;
      end;
   end if;
end Judge;
--  Judge flow-value attainment and all bounded valid competitors.
