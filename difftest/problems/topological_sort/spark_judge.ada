with Topological_Sort;
package Candidate_State is
   Candidate : Topological_Sort.Optional_Order;
   --  Proposed optional ordering returned by Sort.
   Path : Topological_Sort.Paths.Sequence;
   --  Closed simple path obtained by finite cycle search.
end Candidate_State;
--  Transfer candidate data into the original contracts.

with Candidate_State;
with Judge_IO;
package body Topological_Sort is
   function Sort (G : Graph) return Optional_Order is
   begin
      Judge_IO.Entered := True;
      return Candidate_State.Candidate;
   end Sort;
   --  Return the candidate through the original Pre and Post.

   function Witness_Cycle (G : Graph) return Paths.Sequence is
   begin
      return Candidate_State.Path;
   end Witness_Cycle;
   --  Return the finite search certificate through the original cycle contract.

   procedure Lemma_No_Cycle (G : Graph; P : Paths.Sequence) is
   begin
      null;
   end Lemma_No_Cycle;
   --  Execute the original cycle-exclusion contract on the supplied path.
end Topological_Sort;

with Ada.Command_Line;
with Ada.Exceptions;
with Ada.Text_IO;
with Candidate_State;
with Judge_IO;
with Topological_Sort; use Topological_Sort;
with SPARK.Big_Integers; use SPARK.Big_Integers;
procedure Judge is
   Control : constant Boolean := Ada.Command_Line.Argument_Count > 0
     and then Ada.Command_Line.Argument (1) = "control";
   --  Select the ordering-only weakened control.

   function Read_Sequence return Vertices.Sequence is
      Length : constant Natural := Natural'Value (Ada.Text_IO.Get_Line);
      --  Number of framed values.
      Result : Vertices.Sequence;
      --  Sequence assembled in storage order.
   begin
      for I in 1 .. Length loop
         Result := Vertices.Add (Result, Usize'Value (Ada.Text_IO.Get_Line));
      end loop;
      return Result;
   end Read_Sequence;
   --  Read one length-prefixed vertex sequence.
begin
   Ada.Text_IO.Put_Line
     ("BOUNDS Usize " & Usize'Image (Usize'First) & " " & Usize'Image (Usize'Last)
      & " Count " & Count'Image (Count'First) & " " & Count'Image (Count'Last));
   if not Ada.Text_IO.End_Of_File then
      declare
         Id : constant String := Ada.Text_IO.Get_Line;
         --  Stable case identifier.
      begin
         Judge_IO.Entered := False;
         begin
            declare
               Present : constant Boolean := Boolean'Value (Ada.Text_IO.Get_Line);
               --  Whether the proposed result contains an ordering.
               Length : constant Natural := Natural'Value (Ada.Text_IO.Get_Line);
               --  Number of adjacency rows.
               G : Graph;
               --  Original graph constructed from the framed rows.
               Order : Vertices.Sequence;
               --  Candidate ordering read from the wire.
               Result : Optional_Order;
               --  Candidate judged through Sort's contracts.
               Certificate : Paths.Sequence with Ghost;
               --  Original existential cycle witness.
               Path_Length : Natural;
               --  Number of vertices in the closed path.
            begin
               for U in 1 .. Length loop
                  G.Adj := Adjacencies.Add (G.Adj, Read_Sequence);
               end loop;
               Order := Read_Sequence;
               Candidate_State.Candidate :=
                 (if Present then (Present => True, Order => Order)
                  else (Present => False));
               Candidate_State.Path := Paths.Empty_Sequence;
               Path_Length := Natural'Value (Ada.Text_IO.Get_Line);
               for I in 1 .. Path_Length loop
                  Candidate_State.Path := Paths.Add
                    (Candidate_State.Path, Usize'Value (Ada.Text_IO.Get_Line));
               end loop;
               begin
                  Result := Sort (G);
                  if not Control then
                     if Result.Present then
                        Lemma_No_Cycle (G, Candidate_State.Path);
                     else
                        Certificate := Witness_Cycle (G);
                     end if;
                  end if;
                  Ada.Text_IO.Put_Line ("VERDICT " & Id & " true true");
               exception
                  when E : others =>
                     Ada.Text_IO.Put_Line
                       ("VERDICT " & Id & " " & Judge_IO.Failure (E, "topological_sort.ads"));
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
--  Execute the original graph contracts or their ordering-only control.
