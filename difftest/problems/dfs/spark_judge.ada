with Dfs;
package Candidate_State is
   Candidate : Boolean := False;
   --  Candidate reachability returned by the judge-side function.
   Path : Dfs.Vertices.Sequence;
   --  First connecting simple path supplied by finite enumeration.
end Candidate_State;
--  Share candidate outputs with the original graph contracts.

with Candidate_State;
with Judge_IO;
package body Dfs is
   function Dfs_Check_Reachability
     (G : Graph; Start, Target : Usize) return Boolean is
   begin
      Judge_IO.Entered := True;
      return Candidate_State.Candidate;
   end Dfs_Check_Reachability;
   --  Return the case candidate through the original input contract.

   function Witness_Path
     (G : Graph; Start, Target : Usize) return Vertices.Sequence is
   begin
      return Candidate_State.Path;
   end Witness_Path;
   --  Supply the enumerated connecting path to the original soundness contract.

   procedure Lemma_Reachable
     (G : Graph; Start, Target : Usize; P : Vertices.Sequence) is
   begin
      null;
   end Lemma_Reachable;
   --  Execute the original completeness contract for a connecting path.
end Dfs;

with Ada.Command_Line;
with Ada.Exceptions;
with Ada.Text_IO;
with Candidate_State;
with Dfs; use Dfs;
with Judge_IO;
with SPARK.Big_Integers; use SPARK.Big_Integers;
procedure Judge is
   use type Usize;

   procedure Check_Certificate (G : Graph; Start, Target : Usize; Omit : String)
     with Ghost,
       Post => Vertices.Length (Candidate_State.Path) > 0
         and then (Omit = "steps" or else Is_Path (G, Candidate_State.Path))
         and then (Omit = "start" or else Vertices.Get (Candidate_State.Path, 1) = Start)
         and then (Omit = "end" or else
           Vertices.Get (Candidate_State.Path, Vertices.Last (Candidate_State.Path)) = Target);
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
   --  Select the soundness-only control.

   function Read_Sequence return Vertices.Sequence is
      Length : constant Natural := Natural'Value (Ada.Text_IO.Get_Line);
      --  Number of framed vertex values.
      Result : Vertices.Sequence;
      --  Sequence assembled in storage order.
   begin
      for I in 1 .. Length loop
         Result := Vertices.Add (Result, Usize'Value (Ada.Text_IO.Get_Line));
      end loop;
      return Result;
   end Read_Sequence;
   --  Read a length-prefixed vertex sequence.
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
               Candidate : constant Boolean := Boolean'Value (Ada.Text_IO.Get_Line);
               --  Proposed result.
               Start : constant Usize := Usize'Value (Ada.Text_IO.Get_Line);
               --  Zero-based source vertex.
               Target : constant Usize := Usize'Value (Ada.Text_IO.Get_Line);
               --  Zero-based destination vertex.
               Length : constant Natural := Natural'Value (Ada.Text_IO.Get_Line);
               --  Number of adjacency rows.
               G : Graph;
               --  Original graph assembled from the wire representation.
               Result : Boolean;
               --  Candidate returned through the original precondition.
               P : Vertices.Sequence with Ghost;
               --  Path returned through the original witness postcondition.
            begin
               for U in 1 .. Length loop
                  G.Adj := Adjacencies.Add (G.Adj, Read_Sequence);
               end loop;
               Candidate_State.Candidate := Candidate;
               Candidate_State.Path := Read_Sequence;
               begin
                  Result := Dfs_Check_Reachability (G, Start, Target);
                  if Mode /= "scalar" and then Control then
                     Check_Certificate (G, Start, Target, Mode);
                  elsif Result then
                     P := Witness_Path (G, Start, Target);
                  elsif not Control and then Vertices.Length (Candidate_State.Path) > 0 then
                     Lemma_Reachable (G, Start, Target, Candidate_State.Path);
                  end if;
                  Ada.Text_IO.Put_Line ("VERDICT " & Id & " true true");
               exception
                  when E : others =>
                     Ada.Text_IO.Put_Line
                       ("VERDICT " & Id & " " & Judge_IO.Failure (E, (if Control and then Mode /= "scalar"
                          then "judge.adb" else "dfs.ads")));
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
--  Execute original graph contracts and the weakened completeness control.
