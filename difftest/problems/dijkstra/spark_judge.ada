with Dijkstra;
package Candidate_State is
   Supplied : Boolean := False;
   --  Whether this case provides an explicit path certificate.
   Path : Dijkstra.Paths.Sequence;
   --  Independently supplied vertex occurrences.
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
      if Candidate_State.Supplied then
         return Candidate_State.Path;
      end if;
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
with SPARK.Big_Integers; use SPARK.Big_Integers;
with Candidate_State;
with Judge_IO;
procedure Judge is
   use type Usize, I64;
   procedure Check_Certificate (Graph : Weighted_Graph; Start, V : Usize; Omit : String)
     with Ghost,
       Post => Paths.Length (Candidate_State.Path) > 0
         and then (Omit = "steps" or else Is_Path (Graph, Candidate_State.Path))
         and then (Omit = "start" or else Paths.Get (Candidate_State.Path, 1) = Start)
         and then (Omit = "end" or else Paths.Get
           (Candidate_State.Path, Paths.Last (Candidate_State.Path)) = V)
         and then (Omit = "weight" or else Path_Weight (Graph, Candidate_State.Path)
           = Integers.To_Big_Integer (Distances.Element (Candidate_State.Candidate,
               Natural (V) + 1).Distance));
   --  Retain every attaining-path clause except the selected conjunct.
   --  @param Graph Original weighted adjacency graph.
   --  @param Start Required source vertex.
   --  @param V Required destination vertex.
   --  @param Omit Single independently weakened path clause.

   procedure Check_Certificate (Graph : Weighted_Graph; Start, V : Usize; Omit : String) is
   begin
      null;
   end Check_Certificate;
   --  Execute the weakened attaining-path postcondition.

   procedure Check_Lemma (Graph : Weighted_Graph; Start : Usize; Omit : String)
     with Ghost,
       Pre => Is_Path (Graph, Candidate_State.Path)
         and then Paths.Get (Candidate_State.Path, 1) = Start,
       Post => Paths.Get (Candidate_State.Path, Paths.Last (Candidate_State.Path))
           < Usize (Size (Graph))
         and then (Omit = "present" or else Distances.Element
           (Candidate_State.Candidate,
            Natural (Paths.Get (Candidate_State.Path, Paths.Last (Candidate_State.Path))) + 1).Present)
         and then (not Distances.Element (Candidate_State.Candidate,
           Natural (Paths.Get (Candidate_State.Path, Paths.Last (Candidate_State.Path))) + 1).Present
           or else Omit = "bound" or else Path_Weight (Graph, Candidate_State.Path)
             >= Integers.To_Big_Integer (Distances.Element (Candidate_State.Candidate,
               Natural (Paths.Get (Candidate_State.Path, Paths.Last (Candidate_State.Path))) + 1).Distance));
   --  Retain the original competing-path conclusions except one selected clause.
   --  @param Graph Original weighted adjacency graph.
   --  @param Start Required source vertex.
   --  @param Omit Distance presence or weight bound selected for weakening.

   procedure Check_Lemma (Graph : Weighted_Graph; Start : Usize; Omit : String) is
   begin
      null;
   end Check_Lemma;
   --  Execute the weakened competing-path postcondition.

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
         Mode : constant String := Ada.Text_IO.Get_Line;
         --  Scalar comparison or omitted certificate conjunct.
         Kind : constant String := Ada.Text_IO.Get_Line;
         --  Attaining witness or competing-path lemma mode.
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
               V : Usize;
               --  Destination vertex selected by the supplied certificate.
               Certificate : Paths.Sequence with Ghost;
               --  Supplied witness returned through its original contract.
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
               V := Usize'Value (Ada.Text_IO.Get_Line);
               Candidate_State.Supplied := Mode /= "scalar";
               Candidate_State.Path := Paths.Empty_Sequence;
               declare
                  Length : constant Natural := Natural'Value (Ada.Text_IO.Get_Line);
                  --  Number of independently supplied vertices.
               begin
                  for I in 1 .. Length loop
                     Candidate_State.Path := Paths.Add
                       (Candidate_State.Path, Usize'Value (Ada.Text_IO.Get_Line));
                  end loop;
               end;
               begin
                  if Mode /= "scalar" then
                     Result := Shortest_Paths (Graph, Start);
                     if Kind = "lemma" then
                        if Control then
                           Check_Lemma (Graph, Start, Mode);
                        else
                           Lemma_No_Shorter (Graph, Start, Candidate_State.Path);
                        end if;
                     elsif Control then
                        Check_Certificate (Graph, Start, V, Mode);
                     else
                        Certificate := Witness_Path (Graph, Start, V);
                     end if;
                  elsif Control then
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
