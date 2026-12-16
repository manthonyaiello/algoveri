with Cycle_Detection;
package Candidate_State is
   Candidate : Boolean := False;
   --  Boolean returned by the original function's judge body.
   Path : Cycle_Detection.Paths.Sequence := Cycle_Detection.Paths.Empty_Sequence
     with Ghost;
   --  Cycle found by the adapter, or the empty path for an acyclic graph.
end Candidate_State;
--  Share candidate state with the original contract bodies.

with Candidate_State;
with Judge_IO;
package body Cycle_Detection is
   function Has_Cycle (G : Graph) return Boolean is
   begin
      Judge_IO.Entered := True;
      return Candidate_State.Candidate;
   end Has_Cycle;
   --  Return the supplied Boolean candidate.

   function Witness_Cycle (G : Graph) return Paths.Sequence is
   begin
      Judge_IO.Entered := True;
      return Candidate_State.Path;
   end Witness_Cycle;
   --  Supply the adapter's finite path to the original existential contract.

   procedure Lemma_No_Cycle (G : Graph; P : Paths.Sequence) is
   begin
      Judge_IO.Entered := True;
   end Lemma_No_Cycle;
   --  Let the original universal contract check the adapter's selected path.
end Cycle_Detection;

with Ada.Command_Line;
with Ada.Exceptions;
with Ada.Text_IO;
with Cycle_Detection; use Cycle_Detection;
with SPARK.Big_Integers; use SPARK.Big_Integers;
with Candidate_State;
with Judge_IO;
procedure Judge is
   use type Usize;

   function Read_Graph return Graph is
      N : constant Count := Count'Value (Ada.Text_IO.Get_Line);
      --  Number of adjacency rows.
      G : Graph;
      --  Functional adjacency vectors under construction.
   begin
      for U in 1 .. N loop
         declare
            M : constant Count := Count'Value (Ada.Text_IO.Get_Line);
            --  Outgoing row length.
            Row : Vertices.Sequence;
            --  Current row with zero-based vertex values.
         begin
            for I in 1 .. M loop
               Row := Vertices.Add (Row, Usize'Value (Ada.Text_IO.Get_Line));
            end loop;
            G.Adj := Adjacencies.Add (G.Adj, Row);
         end;
      end loop;
      return G;
   end Read_Graph;
   --  Decode all graph rows without changing their order or multiplicity.

   procedure Read_Path is
      N : constant Natural := Natural'Value (Ada.Text_IO.Get_Line);
      --  Number of path vertex occurrences supplied by the adapter.
   begin
      Candidate_State.Path := Paths.Empty_Sequence;
      for I in 1 .. N loop
         declare
            V : constant Usize := Usize'Value (Ada.Text_IO.Get_Line);
            --  Vertex decoded before updating the ghost path.
         begin
            Candidate_State.Path := Paths.Add (Candidate_State.Path, V);
         end;
      end loop;
   end Read_Path;
   --  Decode the adapter's selected counterexample or witness path.

   function Weak (G : Graph) return Boolean
     with Pre => Well_Formed (G), Post => True;
   --  Retain the input contract while accepting either Boolean.

   function Weak (G : Graph) return Boolean is
   begin
      Judge_IO.Entered := True;
      return Candidate_State.Candidate;
   end Weak;

   procedure Check_Certificate (G : Graph; Omit : String)
     with Ghost,
       Post => Paths.Length (Candidate_State.Path) > 0
         and then (Omit = "steps" or else Is_Path (G, Candidate_State.Path))
         and then (Omit = "length" or else Paths.Length (Candidate_State.Path) > 1)
         and then (Omit = "closed" or else Paths.Get (Candidate_State.Path, 1)
           = Paths.Get (Candidate_State.Path, Paths.Last (Candidate_State.Path)));
   --  Check every original cycle clause except the selected weakening.
   --  @param G Original directed graph.
   --  @param Omit Single independently weakened cycle clause.

   procedure Check_Certificate (G : Graph; Omit : String) is
   begin
      null;
   end Check_Certificate;
   --  Execute the weakened supplied-cycle postcondition.

   Control : constant Boolean := Ada.Command_Line.Argument_Count > 0
     and then Ada.Command_Line.Argument (1) = "control";
   --  Whether this invocation uses the weakened contract.
begin
   Ada.Text_IO.Put_Line
     ("BOUNDS Usize " & Usize'Image (Usize'First) & " " & Usize'Image (Usize'Last)
      & " Count " & Count'Image (Count'First) & " " & Count'Image (Count'Last));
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
               G : constant Graph := Read_Graph;
               --  Original graph input.
               Result : Boolean;
               --  Candidate result observed through the selected function.
            begin
               Candidate_State.Candidate := Boolean'Value (Ada.Text_IO.Get_Line);
               Read_Path;
               begin
                  if Mode /= "scalar" then
                     Result := Has_Cycle (G);
                     if Control then
                        Check_Certificate (G, Mode);
                     else
                        Candidate_State.Path := Witness_Cycle (G);
                     end if;
                  elsif Control then
                     Result := Weak (G);
                  else
                     Result := Has_Cycle (G);
                     if Result then
                        Candidate_State.Path := Witness_Cycle (G);
                     else
                        Lemma_No_Cycle (G, Candidate_State.Path);
                     end if;
                  end if;
                  Ada.Text_IO.Put_Line ("VERDICT " & Id & " true true");
               exception
                  when E : others =>
                     Ada.Text_IO.Put_Line
                       ("VERDICT " & Id & " " & Judge_IO.Failure
                          (E, (if Control then "judge.adb" else "cycle_detection.ads")));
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
--  Judge both Skolem obligations through the unchanged original contracts.
