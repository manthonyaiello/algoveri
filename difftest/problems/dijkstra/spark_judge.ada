with Dijkstra;
package Candidate_State is
   Candidate : Dijkstra.Distances.Vector;
   --  Candidate returned by each tested shortest-path function.
   function Find_Path
     (Graph : Dijkstra.Weighted_Graph; Start, V : Dijkstra.Usize;
      Wanted : Dijkstra.I64) return Dijkstra.Paths.Sequence
     with Ghost;
   --  Find a simple path attaining Wanted, or return the source singleton.
end Candidate_State;

with SPARK.Big_Integers; use SPARK.Big_Integers;
package body Candidate_State is
   use Dijkstra;
   use type Usize, I64;

   function Find_Path
     (Graph : Weighted_Graph; Start, V : Usize; Wanted : I64)
      return Paths.Sequence is
      type Visit_Array is array (Natural range <>) of Boolean;
      --  Membership of vertices in the current simple path.
      Seen : Visit_Array (0 .. Size (Graph) - 1) := (others => False);
      --  Vertices already on the current search branch.
      Result : Paths.Sequence := Paths.Add (Paths.Empty_Sequence, Start);
      --  Fallback path and the attained witness when one is found.
      Found : Boolean := False;
      --  Whether a matching witness has been found.

      procedure Search (U : Usize; P : Paths.Sequence; W : Big_Integer);
      --  Enumerate simple path extensions until the desired witness is found.

      procedure Search (U : Usize; P : Paths.Sequence; W : Big_Integer) is
      begin
         if U = V and then W = Integers.To_Big_Integer (Wanted) then
            Result := P;
            Found := True;
            return;
         end if;
         Seen (Natural (U)) := True;
         for I in 1 .. Out_Degree (Graph, Natural (U) + 1) loop
            declare
               E : constant Edge := Edge_At (Graph, Natural (U) + 1, I);
               --  Next outgoing edge on this search branch.
            begin
               if not Found and then not Seen (Natural (E.Target)) then
                  Search (E.Target, Paths.Add (P, E.Target),
                          W + Integers.To_Big_Integer (E.Weight));
               end if;
            end;
         end loop;
         Seen (Natural (U)) := False;
      end Search;
   begin
      Search (Start, Result, To_Big_Integer (0));
      return Result;
   end Find_Path;
end Candidate_State;

with Candidate_State;
with Judge_IO;
package body Dijkstra is
   function Shortest_Paths
     (Graph : Weighted_Graph; Start : Usize) return Distances.Vector is
   begin
      Judge_IO.Entered := True;
      return Candidate_State.Candidate;
   end Shortest_Paths;
   --  Return the supplied candidate under the unchanged original contract.

   function Witness_Path
     (Graph : Weighted_Graph; Start, V : Usize) return Paths.Sequence is
   begin
      return Candidate_State.Find_Path
        (Graph, Start, V, Distances.Element (Candidate_State.Candidate, Natural (V) + 1).Distance);
   end Witness_Path;
   --  Supply an attaining path to the original witness postcondition.

   procedure Lemma_No_Shorter
     (Graph : Weighted_Graph; Start : Usize; P : Paths.Sequence) is
   begin
      null;
   end Lemma_No_Shorter;
   --  Execute the original pathwise minimality and reachability postcondition.
end Dijkstra;

with Ada.Command_Line;
with Ada.Exceptions;
with Ada.Text_IO;
with Dijkstra; use Dijkstra;
with Candidate_State;
with Judge_IO;
procedure Judge is
   use type Usize, I64;
   Control : constant Boolean := Ada.Command_Line.Argument_Count > 0
     and then Ada.Command_Line.Argument (1) = "control";
   --  Select the weakened output contract.

   function Weak (Graph : Weighted_Graph; Start : Usize) return Distances.Vector
     with Pre => Well_Formed (Graph)
       and then Start < Usize (Size (Graph))
       and then Weights_Non_Negative (Graph)
       and then Weights_And_Size_Bounded (Graph),
       Post => Distances.Last_Index (Weak'Result) = Size (Graph);
   --  Judge only output length after the full original input predicate.

   function Weak (Graph : Weighted_Graph; Start : Usize) return Distances.Vector is
   begin
      Judge_IO.Entered := True;
      return Candidate_State.Candidate;
   end Weak;

   procedure Check_Paths (Graph : Weighted_Graph; Start : Usize) with Ghost;
   --  Exercise witness contracts and minimality on every simple path prefix.

   procedure Check_Paths (Graph : Weighted_Graph; Start : Usize) is
      type Visit_Array is array (Natural range <>) of Boolean;
      --  Membership in the current simple path.
      Seen : Visit_Array (0 .. Size (Graph) - 1) := (others => False);
      --  Visited vertices on the current enumeration branch.

      procedure Search (U : Usize; P : Paths.Sequence);
      --  Check the current path and all simple extensions.

      procedure Search (U : Usize; P : Paths.Sequence) is
      begin
         Lemma_No_Shorter (Graph, Start, P);
         Seen (Natural (U)) := True;
         for I in 1 .. Out_Degree (Graph, Natural (U) + 1) loop
            declare
               E : constant Edge := Edge_At (Graph, Natural (U) + 1, I);
               --  Outgoing edge extending the current path.
            begin
               if not Seen (Natural (E.Target)) then
                  Search (E.Target, Paths.Add (P, E.Target));
               end if;
            end;
         end loop;
         Seen (Natural (U)) := False;
      end Search;
   begin
      for I in 1 .. Size (Graph) loop
         if Distances.Element (Candidate_State.Candidate, I).Present then
            declare
               P : constant Paths.Sequence := Witness_Path (Graph, Start, Usize (I - 1));
               --  Original contract checks attainment and both endpoints.
            begin
               null;
            end;
         end if;
      end loop;
      Search (Start, Paths.Add (Paths.Empty_Sequence, Start));
   end Check_Paths;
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
            declare
               Start : constant Usize := Usize'Value (Ada.Text_IO.Get_Line);
               --  Source vertex in zero-based numbering.
               Count : constant Natural := Natural'Value (Ada.Text_IO.Get_Line);
               --  Number of adjacency rows.
               Graph : Weighted_Graph;
               --  Graph preserving row order and edge multiplicity.
               Result : Distances.Vector;
               --  Output returned by the tested function.
            begin
               for U in 1 .. Count loop
                  declare
                     Degree : constant Natural := Natural'Value (Ada.Text_IO.Get_Line);
                     --  Number of stored outgoing pairs.
                     Row : Edges.Vector;
                     --  Current adjacency row.
                  begin
                     for I in 1 .. Degree loop
                        declare
                           Target : constant Usize := Usize'Value (Ada.Text_IO.Get_Line);
                           --  Next stored destination.
                           Weight : constant I64 := I64'Value (Ada.Text_IO.Get_Line);
                           --  Weight belonging to that destination.
                        begin
                           Edges.Append (Row, Edge'(Target, Weight));
                        end;
                     end loop;
                     Adjacencies.Append (Graph.Adj, Row);
                  end;
               end loop;
               Candidate_State.Candidate := Distances.Empty_Vector;
               declare
                  Length : constant Natural := Natural'Value (Ada.Text_IO.Get_Line);
                  --  Number of candidate distance options.
               begin
                  for I in 1 .. Length loop
                     declare
                        Marker : constant String := Ada.Text_IO.Get_Line;
                        --  Presence tag for the next optional distance.
                     begin
                        if Marker = "N" then
                           Distances.Append (Candidate_State.Candidate, Optional_Distance'(Present => False));
                        elsif Marker = "S" then
                           declare
                              D : constant I64 := I64'Value (Ada.Text_IO.Get_Line);
                              --  Signed distance stored in the present option.
                           begin
                              Distances.Append (Candidate_State.Candidate, Optional_Distance'(True, D));
                           end;
                        else
                           raise Constraint_Error;
                        end if;
                     end;
                  end loop;
               end;
               begin
                  if Control then
                     Result := Weak (Graph, Start);
                  else
                     Result := Shortest_Paths (Graph, Start);
                     Check_Paths (Graph, Start);
                  end if;
                  Ada.Text_IO.Put_Line ("VERDICT " & Id & " true true");
               exception
                  when E : others =>
                     Ada.Text_IO.Put_Line
                       ("VERDICT " & Id & " " & Judge_IO.Failure
                          (E, (if Control then "judge.adb" else "dijkstra.ads")));
               end;
            end;
         exception
            when E : others =>
               Ada.Text_IO.Put_Line ("VERDICT " & Id & " error " & Ada.Exceptions.Exception_Name (E));
         end;
      end;
   end if;
end Judge;
--  Judge candidate distances with original graph and ghost path contracts.
