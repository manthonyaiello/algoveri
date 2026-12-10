with Edmond_Karp;
package Candidate_State is
   Candidate : Edmond_Karp.I64 := 0;
   --  Scalar result returned by the judge-side body.
   Witness : Edmond_Karp.Flow_Map with Ghost;
   --  Finite attaining flow selected by the adapter.
end Candidate_State;

with Candidate_State;
with Judge_IO;
package body Edmond_Karp is
   function Max_Flow_Value
     (Graph : Capacity_Graph; S, T : Usize) return I64 is
   begin
      Judge_IO.Entered := True;
      return Candidate_State.Candidate;
   end Max_Flow_Value;
   --  Return the supplied candidate after the original input checks.

   function Witness_Flow
     (Graph : Capacity_Graph; S, T : Usize) return Flow_Map is
   begin
      return Candidate_State.Witness;
   end Witness_Flow;
   --  Return the selected flow for the original attainment contract.

   procedure Lemma_No_Larger_Flow
     (Graph : Capacity_Graph; S, T : Usize; Other : Flow_Map) is
   begin
      null;
   end Lemma_No_Larger_Flow;
   --  Let the original maximality postcondition judge the supplied competing flow.
end Edmond_Karp;

with Ada.Command_Line;
with Ada.Exceptions;
with Ada.Text_IO;
with Edmond_Karp; use Edmond_Karp;
with Candidate_State;
with Judge_IO;
with SPARK.Big_Integers; use SPARK.Big_Integers;
procedure Judge is
   Control : constant Boolean := Ada.Command_Line.Argument_Count > 0
     and then Ada.Command_Line.Argument (1) = "control";
   --  Select attainment alone for the weakened control.
   Graph : Capacity_Graph;
   --  Input graph with its original adjacency ordering.
   S, T : Usize;
   --  Designated source and sink.

   procedure Check_Flows with Ghost;
   --  Enumerate finite flows and execute the original witness and lemma contracts.

   procedure Check_Flows is
      procedure Enumerate (U : Positive; I : Positive; F : Flow_Map);
      --  Assign each stored edge a value in its capacity interval.

      procedure Enumerate (U : Positive; I : Positive; F : Flow_Map) is
      begin
         if U > Size (Graph) then
            if Is_Valid_Flow (Graph, F, Natural (S), Natural (T)) then
               if Flow_Val (Graph, F, Natural (S)) =
                 Amounts.To_Big_Integer (Candidate_State.Candidate)
               then
                  Candidate_State.Witness := F;
               end if;
               if not Control then
                  Lemma_No_Larger_Flow (Graph, S, T, F);
               end if;
            end if;
         elsif I > Out_Degree (Graph, U) then
            Enumerate (U + 1, 1, F);
         else
            declare
               E : constant Edge := Edge_At (Graph, U, I);
               --  Edge whose flow is assigned at this recursion level.
               K : constant Edge_Key :=
                 (To_Big_Integer (U - 1), Vertex_Numbers.To_Big_Integer (E.Target));
               --  Coordinate shared by stored edges and the finite flow map.
            begin
               for Amount in I64 range 0 .. E.Capacity loop
                  Enumerate (U, I + 1,
                    Flow_Maps.Add (F, K, Amounts.To_Big_Integer (Amount)));
               end loop;
            end;
         end if;
      end Enumerate;
   begin
      Candidate_State.Witness := Flow_Maps.Empty_Map;
      Enumerate (1, 1, Flow_Maps.Empty_Map);
      declare
         Witness : constant Flow_Map := Witness_Flow (Graph, S, T);
         --  The original postcondition checks validity and attained value on return.
         pragma Unreferenced (Witness);
      begin
         null;
      end;
   end Check_Flows;
begin
   Ada.Text_IO.Put_Line
     ("BOUNDS Usize " & Usize'Image (Usize'First) & " " & Usize'Image (Usize'Last)
      & " I64 " & I64'Image (I64'First) & " " & I64'Image (I64'Last)
      & " Natural " & Natural'Image (Natural'First) & " " & Natural'Image (Natural'Last));
   if not Ada.Text_IO.End_Of_File then
      declare
         Id : constant String := Ada.Text_IO.Get_Line;
         --  Stable case identifier.
      begin
         Judge_IO.Entered := False;
         begin
            S := Usize'Value (Ada.Text_IO.Get_Line);
            T := Usize'Value (Ada.Text_IO.Get_Line);
            Candidate_State.Candidate := I64'Value (Ada.Text_IO.Get_Line);
            declare
               N : constant Natural := Natural'Value (Ada.Text_IO.Get_Line);
               --  Number of input adjacency rows.
            begin
               for U in 1 .. N loop
                  declare
                     Row : Edges.Vector;
                     --  Outgoing edges of the current vertex.
                     Degree : constant Natural := Natural'Value (Ada.Text_IO.Get_Line);
                     --  Number of explicitly stored outgoing edges.
                  begin
                     for I in 1 .. Degree loop
                        declare
                           V : constant Usize := Usize'Value (Ada.Text_IO.Get_Line);
                           --  Zero-based edge target.
                           C : constant I64 := I64'Value (Ada.Text_IO.Get_Line);
                           --  Edge capacity in the original scalar type.
                        begin
                           Edges.Append (Row, Edge'(V, C));
                        end;
                     end loop;
                     Adjacencies.Append (Graph.Adj, Row);
                  end;
               end loop;
            end;
            begin
               declare
                  Result : constant I64 := Max_Flow_Value (Graph, S, T);
                  --  Execute the original precondition before enumerating any flows.
                  pragma Unreferenced (Result);
               begin
                  Check_Flows;
               end;
               Ada.Text_IO.Put_Line ("VERDICT " & Id & " true true");
            exception
               when E : others =>
                  Ada.Text_IO.Put_Line
                    ("VERDICT " & Id & " " & Judge_IO.Failure (E, "edmond_karp.ads"));
            end;
         exception
            when E : others =>
               Ada.Text_IO.Put_Line
                 ("VERDICT " & Id & " error " & Ada.Exceptions.Exception_Name (E));
         end;
      end;
   end if;
end Judge;
--  Judge a maximum-flow scalar with the unchanged original Skolem contracts.
