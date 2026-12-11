with Bipartite_Check;
package Candidate_State is
   --  Share the decoded candidate with the contract-only body.

   Candidate : Bipartite_Check.Optional_Coloring;
   --  Optional coloring returned by the tested function.
end Candidate_State;

with Candidate_State;
with Judge_IO;
package body Bipartite_Check is
   function Check_Bipartite (G : Graph) return Optional_Coloring is
   begin
      Judge_IO.Entered := True;
      return Candidate_State.Candidate;
   end Check_Bipartite;
   --  Return the candidate through the original contract.

   procedure Lemma_No_Coloring (G : Graph; Colors : Colorings.Sequence) is
   begin
      Judge_IO.Entered := True;
   end Lemma_No_Coloring;
   --  Execute the original rejection contract for the supplied coloring.
end Bipartite_Check;

with Ada.Command_Line;
with Ada.Exceptions;
with Ada.Text_IO;
with Bipartite_Check; use Bipartite_Check;
with Candidate_State;
with Judge_IO;
with SPARK.Big_Integers; use SPARK.Big_Integers;
procedure Judge is
   function Read_Graph return Graph is
      N : constant Natural := Natural'Value (Ada.Text_IO.Get_Line);
      --  Vertex count in the serialized small graph.
      G : Graph;
      --  Adjacency lists accumulated in vertex order.
   begin
      for U in 1 .. N loop
         declare
            M : constant Natural := Natural'Value (Ada.Text_IO.Get_Line);
            --  Number of outgoing entries for this vertex.
            Row : Vertices.Sequence;
            --  Outgoing entries, including their order and duplicates.
         begin
            for V in 1 .. M loop
               Row := Vertices.Add (Row, Usize'Value (Ada.Text_IO.Get_Line));
            end loop;
            G.Adj := Adjacencies.Add (G.Adj, Row);
         end;
      end loop;
      return G;
   end Read_Graph;
   --  Decode the graph without normalizing its edges.

   function Read_Candidate return Optional_Coloring is
      Present : constant Boolean := Boolean'Value (Ada.Text_IO.Get_Line);
      --  Whether the candidate contains a coloring.
      Colors : Colorings.Sequence;
      --  Boolean sequence accumulated in vertex order.
   begin
      if not Present then
         return (Present => False);
      end if;
      declare
         N : constant Natural := Natural'Value (Ada.Text_IO.Get_Line);
         --  Supplied coloring length, independent of graph size.
      begin
         for I in 1 .. N loop
            Colors := Colorings.Add (Colors, Boolean'Value (Ada.Text_IO.Get_Line));
         end loop;
      end;
      return (Present => True, Colors => Colors);
   end Read_Candidate;
   --  Decode None or an arbitrary-length Boolean coloring.

   function Weak (G : Graph) return Optional_Coloring
     with Pre => Well_Formed (G),
       Post => (if Weak'Result.Present then Is_Valid_Coloring (G, Weak'Result.Colors));
   --  Check the original Some branch with unrestricted None results.

   function Weak (G : Graph) return Optional_Coloring is
   begin
      Judge_IO.Entered := True;
      return Candidate_State.Candidate;
   end Weak;

   procedure Check_Rejection (G : Graph; Remaining : Natural;
                              Colors : Colorings.Sequence) with Ghost;
   --  Test the original ghost lemma on every fixed-length Boolean sequence.

   procedure Check_Rejection (G : Graph; Remaining : Natural;
                              Colors : Colorings.Sequence) is
   begin
      if Remaining = 0 then
         Lemma_No_Coloring (G, Colors);
      else
         Check_Rejection (G, Remaining - 1, Colorings.Add (Colors, False));
         Check_Rejection (G, Remaining - 1, Colorings.Add (Colors, True));
      end if;
   end Check_Rejection;

   Control : constant Boolean := Ada.Command_Line.Argument_Count > 0
     and then Ada.Command_Line.Argument (1) = "control";
   --  Whether the action uses the weakened contract.
begin
   Ada.Text_IO.Put_Line
     ("BOUNDS Usize " & Usize'Image (Usize'First) & " " & Usize'Image (Usize'Last)
      & " Length 0 " & Index'Image (Index'Last));
   if not Ada.Text_IO.End_Of_File then
      declare
         Id : constant String := Ada.Text_IO.Get_Line;
         --  Stable identifier for this isolated case.
      begin
         Judge_IO.Entered := False;
         begin
            declare
               G : constant Graph := Read_Graph;
               --  Input passed through the original precondition.
            begin
               Candidate_State.Candidate := Read_Candidate;
               begin
                  declare
                     Answer : constant Optional_Coloring :=
                       (if Control then Weak (G) else Check_Bipartite (G));
                     --  Candidate observed after the function contract executes.
                  begin
                     if not Control and then not Answer.Present then
                        Check_Rejection (G, Natural (Size (G)), Colorings.Empty_Sequence);
                     end if;
                     Ada.Text_IO.Put_Line ("VERDICT " & Id & " true true");
                  end;
               exception
                  when E : others =>
                     Ada.Text_IO.Put_Line
                       ("VERDICT " & Id & " " & Judge_IO.Failure
                          (E, (if Control then "judge.adb" else "bipartite_check.ads")));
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
--  Judge optional colorings against the function and exhaustive ghost contracts.
