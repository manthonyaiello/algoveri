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
with Certificate_Judge;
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
         Mode : constant String := Ada.Text_IO.Get_Line;
         --  Scalar comparison or supplied-certificate control target.
         --  Stable case identifier.
      begin
         if Mode /= "scalar" then
            Certificate_Judge (Id, Mode, Control);
         else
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
         end if;
      end;
   end if;
end Judge;
--  Judge a maximum-flow scalar with the unchanged original Skolem contracts.

with Ada.Exceptions;
with Ada.Text_IO;
with SPARK.Big_Integers; use SPARK.Big_Integers;
with Edmond_Karp; use Edmond_Karp;
with Candidate_State;
with Judge_IO;
procedure Certificate_Judge (Id, Target : String; Control : Boolean) is

   Kind : constant String := Ada.Text_IO.Get_Line;
   --  Witness attainment or competitor-bound comparison.
   Candidate : constant I64 := I64'Value (Ada.Text_IO.Get_Line);
   --  Supplied scalar flow value.
   S : constant Usize := Usize'Value (Ada.Text_IO.Get_Line);
   --  Source vertex.
   T : constant Usize := Usize'Value (Ada.Text_IO.Get_Line);
   --  Sink vertex.
   N : constant Natural := Natural'Value (Ada.Text_IO.Get_Line);
   --  Graph and matrix dimension.
   Graph : Capacity_Graph;
   --  Supplied capacity graph.
   Cert : Flow_Map := Flow_Maps.Empty_Map with Ghost;
   --  Arbitrary signed flow matrix.
   Result : I64;
   --  Scalar checked by the original input contract.
   procedure Weak_Certificate
     with Ghost, Post =>
       (for all K of Cert =>
          (if Flow_Maps.Get (Cert, K) > 0 then
             (Target = "edmond_karp.edge_support"
              or else Fits_Capacity (Graph, K.U, K.V, 0))
             and then
               (Target = "edmond_karp.capacity"
                or else not Fits_Capacity (Graph, K.U, K.V, 0)
                or else Fits_Capacity (Graph, K.U, K.V, Flow_Maps.Get (Cert, K)))))
       and
       then (Target = "edmond_karp.conservation" or else Is_Conserved (Graph, Cert, Natural (S), Natural
       (T))) and then (Target = "edmond_karp.nonnegative" or else (for all K of Cert => Flow_Maps.Get
       (Cert, K) >= 0)) and then (if Kind = "lemma" then (Target = "edmond_karp.upper_bound" or else
       Flow_Val (Graph, Cert, Natural (S)) <= Amounts.To_Big_Integer (Candidate)) else (Target =
       "edmond_karp.attainment" or else Flow_Val (Graph, Cert, Natural (S)) = Amounts.To_Big_Integer
       (Candidate)));
   --  Retain every certificate conjunct except the selected weakening.
   procedure Weak_Certificate is
   begin
      null;
   end Weak_Certificate;
   --  Execute the selected weakened certificate contract.

begin
   Judge_IO.Entered := False;
   for U in 1 .. N loop
      declare
         Degree : constant Natural := Natural'Value (Ada.Text_IO.Get_Line);
         --  Number of stored outgoing edges.
         Row : Edges.Vector;
         --  Outgoing capacity entries.
      begin
         for I in 1 .. Degree loop
            declare
               V : constant Usize := Usize'Value (Ada.Text_IO.Get_Line);
               --  Stored edge target.
               C : constant I64 := I64'Value (Ada.Text_IO.Get_Line);
               --  Stored edge capacity.
            begin
               Edges.Append (Row, (V, C));
            end;
         end loop;
         Adjacencies.Append (Graph.Adj, Row);
      end;
   end loop;
   for U in 1 .. N loop
      for V in 1 .. N loop
         Cert := Flow_Maps.Add (Cert, (To_Big_Integer (U - 1), To_Big_Integer (V - 1)),
                                From_String (Ada.Text_IO.Get_Line));
      end loop;
   end loop;
   Candidate_State.Candidate := Candidate;
   Candidate_State.Witness := Cert;
   Result := Max_Flow_Value (Graph, S, T);
   if Control then
      Weak_Certificate;
   else
      if Kind = "lemma" then
         Lemma_No_Larger_Flow (Graph, S, T, Cert);
      else
         declare
            Checked : constant Flow_Map := Witness_Flow (Graph, S, T) with Ghost;
            --  Signed matrix checked by the original witness contract.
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
          (E, (if Control then "certificate_judge.adb" else "edmond_karp.ads")));
end Certificate_Judge;
--  Judge the supplied witness separately from the scalar existential.
--  @param Id Stable identifier for the supplied certificate.
--  @param Target Conjunct selected for the control weakening.
--  @param Control True selects the independently weakened certificate contract.
