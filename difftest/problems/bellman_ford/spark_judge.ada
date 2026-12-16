with Bellman_Ford;
package Candidate_State is
   Candidate : Bellman_Ford.Optional_Distances;
   --  Candidate observed by the original result and ghost contracts.
   Certificate_Mode : Character := 'A';
   --  Automatic search, supplied attaining path, or supplied cycle.
   Certificate_Vertex : Bellman_Ford.Usize := 0;
   --  Vertex whose attaining witness is supplied directly.
   Certificate : Bellman_Ford.Paths.Sequence;
   --  Supplied vertex sequence retaining order and repeated vertices.
end Candidate_State;
--  Share a candidate with the contract-only package body.

with Candidate_State;
with Judge_IO;
package body Bellman_Ford is
   function Shortest_Paths
     (Graph : Weighted_Graph; Start : Usize) return Optional_Distances is
   begin
      Judge_IO.Entered := True;
      return Candidate_State.Candidate;
   end Shortest_Paths;
   --  Return the candidate so the original contract judges its result length.

   function Find_Path
     (Graph : Weighted_Graph; P : Paths.Sequence; Remaining : Natural;
      Cycle : Boolean; V : Usize; Distance : Big_Integer) return Paths.Sequence
     with Ghost
   is
      Last_Vertex : constant Usize := Paths.Get (P, Paths.Last (P));
      --  Current endpoint of the search prefix.
   begin
      if (if Cycle then
            Paths.Length (P) > 1
            and then Paths.Get (P, 1) = Last_Vertex
            and then Path_Weight (Graph, P) < 0
          else Last_Vertex = V and then Path_Weight (Graph, P) = Distance)
      then
         return P;
      end if;
      if Remaining > 0 then
         for I in 1 .. Out_Degree (Graph, Natural (Last_Vertex) + 1) loop
            declare
               Next_Path : constant Paths.Sequence := Find_Path
                 (Graph, Paths.Add (P, Edge_At (Graph, Natural (Last_Vertex) + 1, I).Target),
                  Remaining - 1, Cycle, V, Distance);
               --  First matching extension, or the empty sequence.
            begin
               if Paths.Length (Next_Path) > 0 then
                  return Next_Path;
               end if;
            end;
         end loop;
      end if;
      return Paths.Empty_Sequence;
   end Find_Path;
   --  Search walks extending P for an attaining path or a negative cycle.

   function Witness_Path
     (Graph : Weighted_Graph; Start, V : Usize) return Paths.Sequence is
   begin
      if Candidate_State.Certificate_Mode = 'P'
        and then Candidate_State.Certificate_Vertex = V
      then
         return Candidate_State.Certificate;
      end if;
      return Find_Path
        (Graph, Paths.Add (Paths.Empty_Sequence, Start), Size (Graph), False, V,
         Integers.To_Big_Integer
           (Distances.Element (Candidate_State.Candidate.Dists, Natural (V) + 1).Distance));
   end Witness_Path;
   --  Return the supplied witness or search for an automatic attaining path.

   procedure Lemma_No_Shorter
     (Graph : Weighted_Graph; Start : Usize; P : Paths.Sequence) is
   begin
      null;
   end Lemma_No_Shorter;
   --  Evaluate the original lemma contract on the supplied path.

   function Witness_Negative_Cycle
     (Graph : Weighted_Graph; Start : Usize) return Paths.Sequence is
   begin
      if Candidate_State.Certificate_Mode = 'C' then
         return Candidate_State.Certificate;
      end if;
      for U in 1 .. Size (Graph) loop
         declare
            Found : constant Paths.Sequence := Find_Path
              (Graph, Paths.Add (Paths.Empty_Sequence, Usize (U - 1)),
               Size (Graph), True, 0, To_Big_Integer (0));
            --  Negative closed walk starting at this graph vertex.
         begin
            if Paths.Length (Found) > 0 then
               return Found;
            end if;
         end;
      end loop;
      return Paths.Empty_Sequence;
   end Witness_Negative_Cycle;
   --  Return the supplied certificate or search for an automatic negative cycle.
end Bellman_Ford;

with Ada.Command_Line;
with Ada.Exceptions;
with Ada.Text_IO;
with Bellman_Ford; use Bellman_Ford;
with Candidate_State;
with Judge_IO;
with SPARK.Big_Integers;
procedure Judge is
   use SPARK.Big_Integers;
   use type Usize, I64;

   function Read_Graph return Weighted_Graph is
      Count : constant Natural := Natural'Value (Ada.Text_IO.Get_Line);
      --  Number of adjacency rows.
      Graph : Weighted_Graph;
      --  Graph retaining the input's edge order and multiplicity.
   begin
      for U in 1 .. Count loop
         declare
            Degree : constant Natural := Natural'Value (Ada.Text_IO.Get_Line);
            --  Number of entries in this row.
            Row : Edges.Vector;
            --  Row under construction.
         begin
            for I in 1 .. Degree loop
               declare
                  Target : constant Usize := Usize'Value (Ada.Text_IO.Get_Line);
                  --  Destination read before its signed weight.
                  Weight : constant I64 := I64'Value (Ada.Text_IO.Get_Line);
                  --  Signed edge weight.
               begin
                  Edges.Append (Row, Edge'(Target, Weight));
               end;
            end loop;
            Adjacencies.Append (Graph.Adj, Row);
         end;
      end loop;
      return Graph;
   end Read_Graph;
   --  Decode a graph from the framed native protocol.

   function Read_Candidate return Optional_Distances is
      Marker : constant String := Ada.Text_IO.Get_Line;
      --  Presence marker for the entire result.
      Values : Distances.Vector;
      --  Optional vertex distances in candidate order.
   begin
      if Marker = "N" then
         return (Present => False);
      elsif Marker /= "S" then
         raise Constraint_Error;
      end if;
      declare
         Count : constant Natural := Natural'Value (Ada.Text_IO.Get_Line);
         --  Number of optional distances.
      begin
         for V in 1 .. Count loop
            declare
               Item : constant String := Ada.Text_IO.Get_Line;
               --  Presence marker for a vertex distance.
            begin
               if Item = "N" then
                  Distances.Append (Values, Optional_Distance'(Present => False));
               elsif Item = "S" then
                  Distances.Append
                    (Values, Optional_Distance'
                       (Present => True, Distance => I64'Value (Ada.Text_IO.Get_Line)));
               else
                  raise Constraint_Error;
               end if;
            end;
         end loop;
      end;
      return (Present => True, Dists => Values);
   end Read_Candidate;
   --  Decode a candidate without changing the original result types.

   procedure Read_Certificate is
      Marker : constant String := Ada.Text_IO.Get_Line;
      --  Certificate selection independent of the candidate result.
   begin
      if Marker /= "A" and then Marker /= "P" and then Marker /= "C" then
         raise Constraint_Error;
      end if;
      Candidate_State.Certificate_Mode := Marker (Marker'First);
      if Marker /= "A" then
         Candidate_State.Certificate_Vertex := Usize'Value (Ada.Text_IO.Get_Line);
         declare
            Count : constant Natural := Natural'Value (Ada.Text_IO.Get_Line);
            --  Number of supplied vertices, including empty certificates.
         begin
            Candidate_State.Certificate := Paths.Empty_Sequence;
            for I in 1 .. Count loop
               Candidate_State.Certificate := Paths.Add
                 (Candidate_State.Certificate, Usize'Value (Ada.Text_IO.Get_Line));
            end loop;
         end;
      end if;
   end Read_Certificate;
   --  Decode the supplied witness verbatim before exercising original contracts.

   procedure Check_Paths
     (Graph : Weighted_Graph; Start : Usize; P : Paths.Sequence;
      Remaining : Natural) with Ghost is
      Endpoint : constant Usize := Paths.Get (P, Paths.Last (P));
      --  Last vertex in the currently enumerated path.
   begin
      Lemma_No_Shorter (Graph, Start, P);
      if Remaining > 0 then
         for I in 1 .. Out_Degree (Graph, Natural (Endpoint) + 1) loop
            Check_Paths
              (Graph, Start,
               Paths.Add (P, Edge_At (Graph, Natural (Endpoint) + 1, I).Target),
               Remaining - 1);
         end loop;
      end if;
   end Check_Paths;
   --  Exercise the original lower-bound lemma on finite walks from Start.

   function Weak
     (Graph : Weighted_Graph; Start : Usize) return Optional_Distances
     with Pre => Well_Formed (Graph)
       and then Start < Usize (Size (Graph))
       and then Weights_And_Size_Bounded (Graph),
       Post => (if Weak'Result.Present then
                  Distances.Last_Index (Weak'Result.Dists) = Size (Graph));
   --  Check the original input predicate and candidate result length.

   function Weak
     (Graph : Weighted_Graph; Start : Usize) return Optional_Distances is
   begin
      Judge_IO.Entered := True;
      return Candidate_State.Candidate;
   end Weak;

   function Weak_Path
     (Graph : Weighted_Graph; Start, V : Usize; Omit : String) return Paths.Sequence
     with Ghost,
       Pre => Well_Formed (Graph) and then Start < Usize (Size (Graph))
         and then Weights_And_Size_Bounded (Graph) and then V < Usize (Size (Graph))
         and then Candidate_State.Candidate.Present
         and then Distances.Element (Candidate_State.Candidate.Dists, Natural (V) + 1).Present,
       Post => Paths.Length (Weak_Path'Result) > 0
         and then (Omit = "bellman_ford.path.path" or else Is_Path (Graph, Weak_Path'Result))
         and then (Omit = "bellman_ford.path.start" or else Paths.Get (Weak_Path'Result, 1) = Start)
         and then (Omit = "bellman_ford.path.end" or else
           Paths.Get (Weak_Path'Result, Paths.Last (Weak_Path'Result)) = V)
         and then (Omit = "bellman_ford.path.weight" or else
           Path_Weight (Graph, Weak_Path'Result) = Integers.To_Big_Integer
             (Distances.Element (Candidate_State.Candidate.Dists, Natural (V) + 1).Distance));
   --  Check the supplied attaining path while weakening one named conjunct.
   --  @param Graph Original weighted graph.
   --  @param Start Required source vertex.
   --  @param V Vertex whose distance is certified.
   --  @param Omit Named path conjunct selected by the control case.
   --  @return Supplied attaining path.

   function Weak_Path
     (Graph : Weighted_Graph; Start, V : Usize; Omit : String) return Paths.Sequence is
   begin
      return Candidate_State.Certificate;
   end Weak_Path;
   --  Return the supplied path through its single-conjunct control contract.

   function Weak_Cycle
     (Graph : Weighted_Graph; Start : Usize; Omit : String) return Paths.Sequence
     with Ghost,
       Pre => Well_Formed (Graph) and then Start < Usize (Size (Graph))
         and then Weights_And_Size_Bounded (Graph) and then not Candidate_State.Candidate.Present,
       Post => Paths.Length (Weak_Cycle'Result) > 1
         and then (Omit = "bellman_ford.cycle.path" or else Is_Path (Graph, Weak_Cycle'Result))
         and then (Omit = "bellman_ford.cycle.closed" or else
           Paths.Get (Weak_Cycle'Result, 1) = Paths.Get (Weak_Cycle'Result, Paths.Last (Weak_Cycle'Result)))
         and then (Omit = "bellman_ford.cycle.negative" or else Path_Weight (Graph, Weak_Cycle'Result) < 0);
   --  Check a supplied cycle while weakening its named independent conjunct.
   --  @param Graph Original weighted graph.
   --  @param Start Bounded source of the original result contract.
   --  @param Omit Named cycle conjunct selected by the control case.
   --  @return Supplied proposed negative cycle.

   function Weak_Cycle
     (Graph : Weighted_Graph; Start : Usize; Omit : String) return Paths.Sequence is
   begin
      return Candidate_State.Certificate;
   end Weak_Cycle;
   --  Return the supplied cycle through its single-conjunct control contract.

   Control : constant Boolean := Ada.Command_Line.Argument_Count > 0
     and then Ada.Command_Line.Argument (1) = "control";
   --  Whether to select the weakened contract.
begin
   Ada.Text_IO.Put_Line
     ("BOUNDS Usize " & Usize'Image (Usize'First) & " " & Usize'Image (Usize'Last)
      & " I64 " & I64'Image (I64'First) & " " & I64'Image (I64'Last));
   if not Ada.Text_IO.End_Of_File then
      declare
         Id : constant String := Ada.Text_IO.Get_Line;
         --  Case identifier passed through unchanged.
      begin
         Judge_IO.Entered := False;
         begin
            declare
               Target : constant String := Ada.Text_IO.Get_Line;
               --  Named certificate control, or the broad control marker.
               Start : constant Usize := Usize'Value (Ada.Text_IO.Get_Line);
               --  Start vertex decoded before the graph.
               Graph : constant Weighted_Graph := Read_Graph;
               --  Input graph judged by the original precondition.
            begin
               Candidate_State.Candidate := Read_Candidate;
               Read_Certificate;
               begin
                  declare
                     Result : constant Optional_Distances :=
                       (if Control then Weak (Graph, Start) else Shortest_Paths (Graph, Start));
                     --  Candidate after the original or weakened length check.
                  begin
                     if not Control or else Target /= "-" then
                        if Result.Present then
                           for V in 1 .. Size (Graph) loop
                              if Distances.Element (Result.Dists, V).Present then
                                 declare
                                    P : constant Paths.Sequence :=
                                      (if Control and then Candidate_State.Certificate_Mode = 'P'
                                         and then Candidate_State.Certificate_Vertex = Usize (V - 1)
                                       then Weak_Path (Graph, Start, Usize (V - 1), Target)
                                       else Witness_Path (Graph, Start, Usize (V - 1))) with Ghost;
                                    --  Attaining path checked by its original postcondition.
                                    pragma Unreferenced (P);
                                 begin
                                    null;
                                 end;
                              end if;
                           end loop;
                           Check_Paths
                             (Graph, Start, Paths.Add (Paths.Empty_Sequence, Start), Size (Graph) + 1);
                        else
                           declare
                              P : constant Paths.Sequence :=
                                (if Control then Weak_Cycle (Graph, Start, Target)
                                 else Witness_Negative_Cycle (Graph, Start))
                                with Ghost;
                              --  Negative closed walk checked by its original postcondition.
                              pragma Unreferenced (P);
                           begin
                              null;
                           end;
                        end if;
                     end if;
                     Ada.Text_IO.Put_Line ("VERDICT " & Id & " true true");
                  end;
               exception
                  when E : others =>
                     Ada.Text_IO.Put_Line
                       ("VERDICT " & Id & " " & Judge_IO.Failure
                          (E, (if Control then "judge.adb" else "bellman_ford.ads")));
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
--  Judge graph candidates through the original path and cycle contracts.
