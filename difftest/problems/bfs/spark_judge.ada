with BFS;
package Candidate_State is
   Candidate : BFS.Optional_Distance;
   --  Optional distance supplied by the case.
   Shortest : BFS.Paths.Sequence;
   --  Independently generated minimum-path certificate, empty if unreachable.
end Candidate_State;
--  Share the candidate and certificate with the original contract bodies.

with Candidate_State;
with Judge_IO;
package body BFS is
   function BFS_Shortest_Path
     (G : Graph; Start, Target : Usize) return Optional_Distance is
   begin
      Judge_IO.Entered := True;
      return Candidate_State.Candidate;
   end BFS_Shortest_Path;
   --  Return the case's candidate after the original precondition is checked.

   function Witness_Path
     (G : Graph; Start, Target : Usize) return Paths.Sequence is
   begin
      return Candidate_State.Shortest;
   end Witness_Path;
   --  Subject the supplied certificate to the original existential contract.

   procedure Lemma_No_Shorter
     (G : Graph; Start, Target : Usize; P : Paths.Sequence) is
   begin
      null;
   end Lemma_No_Shorter;
   --  Execute the original universal contract at the minimum-path certificate.
end BFS;

with Ada.Command_Line;
with Ada.Exceptions;
with Ada.Text_IO;
with BFS; use BFS;
with SPARK.Big_Integers; use SPARK.Big_Integers;
with Candidate_State;
with Judge_IO;
procedure Judge is
   use type Usize;

   function Weak (G : Graph; Start, Target : Usize) return Optional_Distance
     with Pre => Well_Formed (G) and then Size (G) <= 10_000
       and then Start < Usize (Size (G))
       and then Target < Usize (Size (G));
   --  Keep the original input predicate for the weakened contract arm.

   function Weak (G : Graph; Start, Target : Usize) return Optional_Distance is
   begin
      Judge_IO.Entered := True;
      return Candidate_State.Candidate;
   end Weak;

   function Weak_Witness
     (G : Graph; Start, Target : Usize) return Paths.Sequence
     with Ghost,
       Post => Is_Path (G, Weak_Witness'Result)
         and then Paths.Get (Weak_Witness'Result, 1) = Start
         and then Paths.Get
           (Weak_Witness'Result, Paths.Last (Weak_Witness'Result)) = Target;
   --  Keep path validity and endpoints while permitting every reported distance.

   function Weak_Witness
     (G : Graph; Start, Target : Usize) return Paths.Sequence is
   begin
      return Candidate_State.Shortest;
   end Weak_Witness;

   procedure Weak_Lemma
     (G : Graph; Start, Target : Usize; P : Paths.Sequence)
     with Ghost,
       Pre => Is_Path (G, P)
         and then Paths.Get (P, 1) = Start
         and then Paths.Get (P, Paths.Last (P)) = Target,
       Post => Candidate_State.Candidate.Present;
   --  Keep the None reachability obligation while omitting the distance inequality.

   procedure Weak_Lemma
     (G : Graph; Start, Target : Usize; P : Paths.Sequence) is
   begin
      null;
   end Weak_Lemma;

   procedure Check_Post
     (G : Graph; Start, Target : Usize; Result : Optional_Distance;
      Reachable, Control : Boolean) with Ghost;
   --  Check the universal minimum before using its certificate as a witness.

   procedure Check_Post
     (G : Graph; Start, Target : Usize; Result : Optional_Distance;
      Reachable, Control : Boolean) is
   begin
      if Reachable then
         if Control then
            Weak_Lemma (G, Start, Target, Candidate_State.Shortest);
         else
            Lemma_No_Shorter (G, Start, Target, Candidate_State.Shortest);
         end if;
      end if;
      if Result.Present then
         declare
            P : constant Paths.Sequence :=
              (if Control then Weak_Witness (G, Start, Target)
               else Witness_Path (G, Start, Target));
            --  The function call executes the witness postcondition.
         begin
            null;
         end;
      end if;
   end Check_Post;

   procedure Check_Certificate (G : Graph; Start, Target : Usize; Omit : String)
     with Ghost,
       Post => Paths.Length (Candidate_State.Shortest) > 0
         and then (Omit = "steps" or else Is_Path (G, Candidate_State.Shortest))
         and then (Omit = "start" or else Paths.Get (Candidate_State.Shortest, 1) = Start)
         and then (Omit = "end" or else
           Paths.Get (Candidate_State.Shortest, Paths.Last (Candidate_State.Shortest)) = Target)
         and then (Omit = "length" or else Paths.Length (Candidate_State.Shortest) =
           Integers.To_Big_Integer (Candidate_State.Candidate.Distance) + 1);
   --  Check each retained original path conjunct.
   --  @param G Original directed graph.
   --  @param Start Required first vertex.
   --  @param Target Required final vertex.
   --  @param Omit Single conjunct omitted by the seeded control.

   procedure Check_Certificate (G : Graph; Start, Target : Usize; Omit : String) is
   begin
      null;
   end Check_Certificate;
   --  Execute the weakened supplied-path postcondition.

   Control : constant Boolean := Ada.Command_Line.Argument_Count > 0
     and then Ada.Command_Line.Argument (1) = "control";
   --  Select the weakened contract arm.
begin
   Ada.Text_IO.Put_Line
     ("BOUNDS U64 " & Usize'Image (Usize'First) & " " & Usize'Image (Usize'Last)
      & " Natural " & Natural'Image (Natural'First) & " " & Natural'Image (Natural'Last)
      & " Edge_Count " & Edge_Count'Image (Edge_Count'First) & " "
      & Edge_Count'Image (Edge_Count'Last));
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
               G : Graph;
               --  Directed graph preserving row order and repeated edges.
               Count : constant Natural := Natural'Value (Ada.Text_IO.Get_Line);
               --  Number of adjacency rows.
            begin
               for U in 1 .. Count loop
                  declare
                     Row : Edges.Sequence;
                     --  Destinations in this adjacency row.
                     Degree : constant Edge_Count :=
                       Edge_Count'Value (Ada.Text_IO.Get_Line);
                     --  Number of stored destinations.
                  begin
                     for I in 1 .. Degree loop
                        Row := Edges.Add (Row, Usize'Value (Ada.Text_IO.Get_Line));
                     end loop;
                     Adjacencies.Append (G.Adj, Row);
                  end;
               end loop;
               declare
                  Start : constant Usize := Usize'Value (Ada.Text_IO.Get_Line);
                  --  Zero-based source vertex.
                  Target : constant Usize := Usize'Value (Ada.Text_IO.Get_Line);
                  --  Zero-based destination vertex.
                  Present : constant Boolean := Ada.Text_IO.Get_Line = "1";
                  --  Distinguish an absent result from every distance, including zero.
               begin
                  Candidate_State.Candidate :=
                    (if Present then (Present => True,
                        Distance => Usize'Value (Ada.Text_IO.Get_Line))
                     else (Present => False));
                  declare
                     Length : constant Natural := Natural'Value (Ada.Text_IO.Get_Line);
                     --  Number of vertices in the minimum-path certificate.
                     Result : Optional_Distance;
                     --  Candidate observed through the tested declaration.
                  begin
                     Candidate_State.Shortest := Paths.Empty_Sequence;
                     for I in 1 .. Length loop
                        Candidate_State.Shortest := Paths.Add
                          (Candidate_State.Shortest, Usize'Value (Ada.Text_IO.Get_Line));
                     end loop;
                     begin
                        Result := (if Control then Weak (G, Start, Target)
                                   else BFS_Shortest_Path (G, Start, Target));
                        if Mode = "scalar" then
                           Check_Post (G, Start, Target, Result, Length > 0, Control);
                        elsif Control then
                           Check_Certificate (G, Start, Target, Mode);
                        else
                           declare
                              Supplied : constant Paths.Sequence := Witness_Path (G, Start, Target)
                                with Ghost;
                              --  Supplied list checked by the original witness contract.
                           begin
                              null;
                           end;
                        end if;
                        Ada.Text_IO.Put_Line ("VERDICT " & Id & " true true");
                     exception
                        when E : others =>
                           Ada.Text_IO.Put_Line
                             ("VERDICT " & Id & " " & Judge_IO.Failure
                                (E, (if Control then "judge.adb" else "bfs.ads")));
                     end;
                  end;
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
--  Check optional distances with the unchanged or weakened Skolem contracts.
