with Max_Matching;
package Candidate_State is
   Size : Max_Matching.Usize := 0;
   --  Candidate scalar returned through the original declaration.
   Witness : Max_Matching.Matching;
   --  Auxiliary matching certificate supplied by the case.
end Candidate_State;
--  Transfer the scalar and certificate to the contract bodies.

with Candidate_State;
with Judge_IO;
package body Max_Matching is
   function Max_Bipartite_Matching (Graph : Bipartite_Graph) return Usize is
   begin
      Judge_IO.Entered := True;
      return Candidate_State.Size;
   end Max_Bipartite_Matching;
   --  Return the candidate through the original graph precondition.

   function Witness_Matching (Graph : Bipartite_Graph) return Matching is
   begin
      return Candidate_State.Witness;
   end Witness_Matching;
   --  Return the certificate through matching validity and cardinality checks.

   procedure Lemma_No_Larger_Matching
     (Graph : Bipartite_Graph; Other : Matching) is
   begin
      null;
   end Lemma_No_Larger_Matching;
   --  Execute the original upper-bound contract on a finite matching.
end Max_Matching;

with Ada.Command_Line;
with Ada.Exceptions;
with Ada.Text_IO;
with Candidate_State;
with Judge_IO;
with Max_Matching; use Max_Matching;
with SPARK.Big_Integers; use SPARK.Big_Integers;
with Ada.Containers;
procedure Judge is
   Control : constant Boolean := Ada.Command_Line.Argument_Count > 0
     and then Ada.Command_Line.Argument (1) = "control";
   --  Select the control that omits the universal upper bound.

   function Read_Row return Neighbors.Sequence is
      Length : constant Natural := Natural'Value (Ada.Text_IO.Get_Line);
      --  Number of framed neighbors.
      Result : Neighbors.Sequence;
      --  Mathematical sequence assembled in storage order.
   begin
      for I in 1 .. Length loop
         Result := Neighbors.Add (Result, Usize'Value (Ada.Text_IO.Get_Line));
      end loop;
      return Result;
   end Read_Row;
   --  Decode a length-prefixed adjacency row.

   procedure Check_All
     (Graph : Bipartite_Graph; U : Natural; M : Matching)
     with Ghost;
   --  Enumerate every disjoint edge subset by its left endpoints.

   procedure Check_All
     (Graph : Bipartite_Graph; U : Natural; M : Matching) is
   begin
      if U = Adjacencies.Last_Index (Graph.Adj) then
         Lemma_No_Larger_Matching (Graph, M);
      else
         Check_All (Graph, U + 1, M);
         for V of Adjacencies.Element (Graph.Adj, U + 1) loop
            declare
               E : constant Edge :=
                 (To_Big_Integer (U), Sizes.To_Big_Integer (V));
               --  One stored edge for the current left endpoint.
               Next : constant Matching := Matchings.Add (M, E);
               --  Candidate extension of the selected edge subset.
            begin
               if Is_Disjoint (Next) then
                  Check_All (Graph, U + 1, Next);
               end if;
            end;
         end loop;
      end if;
   end Check_All;

   function Left_Disjoint (M : Matching) return Boolean is
     (for all E1 of M => (for all E2 of M => (if E1 /= E2 then E1.U /= E2.U)))
     with Ghost => SPARKlib_Full;
   --  Return whether distinct matching edges have distinct left endpoints.
   --  @param M Finite edge set preserving mathematical endpoints.
   --  @return True when no two distinct edges share a left vertex.

   function Right_Disjoint (M : Matching) return Boolean is
     (for all E1 of M => (for all E2 of M => (if E1 /= E2 then E1.V /= E2.V)))
     with Ghost => SPARKlib_Full;
   --  Return whether distinct matching edges have distinct right endpoints.
   --  @param M Finite edge set preserving mathematical endpoints.
   --  @return True when no two distinct edges share a right vertex.

   function Weak_Witness (Graph : Bipartite_Graph; Omit : String) return Matching
     with Ghost => SPARKlib_Full,
       Pre => Well_Formed (Graph) and then Size_Bounded (Graph),
       Post => (Omit = "max_matching.valid_edges" or else
           Matching_Valid_Edges (Graph, Weak_Witness'Result))
         and then (Omit = "max_matching.left_disjoint" or else Left_Disjoint (Weak_Witness'Result))
         and then (Omit = "max_matching.right_disjoint" or else Right_Disjoint (Weak_Witness'Result))
         and then (Omit = "max_matching.cardinality" or else Matchings.Length (Weak_Witness'Result)
           = Sizes.To_Big_Integer (Candidate_State.Size));
   --  Check a supplied matching while weakening one named witness conjunct.
   --  @param Graph Original graph with bounded natural vertex metadata.
   --  @param Omit Named edge, disjointness or cardinality conjunct to omit.
   --  @return Supplied matching set.

   function Weak_Witness (Graph : Bipartite_Graph; Omit : String) return Matching is
   begin
      return Candidate_State.Witness;
   end Weak_Witness;
   --  Return the supplied matching through its individual control contract.
begin
   Ada.Text_IO.Put_Line
     ("BOUNDS Usize " & Usize'Image (Usize'First) & " " & Usize'Image (Usize'Last)
      & " Count " & Ada.Containers.Count_Type'Image (0)
      & " " & Ada.Containers.Count_Type'Image (Adjacencies.Capacity_Range'Last));
   if not Ada.Text_IO.End_Of_File then
      declare
         Id : constant String := Ada.Text_IO.Get_Line;
         --  Stable case identifier.
         Mode : constant String := Ada.Text_IO.Get_Line;
         --  Scalar maximum or instantiated matching-witness comparison.
         Target : constant String := Ada.Text_IO.Get_Line;
         --  Named witness conjunct selected for the control.
      begin
         Judge_IO.Entered := False;
         begin
            declare
               Left_Size : constant Usize := Usize'Value (Ada.Text_IO.Get_Line);
               --  Declared left vertex count.
               Right_Size : constant Usize := Usize'Value (Ada.Text_IO.Get_Line);
               --  Declared right vertex count.
               Length : constant Natural := Natural'Value (Ada.Text_IO.Get_Line);
               --  Number of stored adjacency rows.
               Graph : Bipartite_Graph;
               --  Original graph assembled from the case.
               Result : Usize;
               --  Scalar returned through the original function.
               Certificate : Matching with Ghost;
               --  Certificate checked through the original witness function.
               Witness_Length : Natural;
               --  Number of framed mathematical edges.
            begin
               Graph.Left_Size := Left_Size;
               Graph.Right_Size := Right_Size;
               for U in 1 .. Length loop
                  Adjacencies.Append (Graph.Adj, Read_Row);
               end loop;
               Candidate_State.Size := Usize'Value (Ada.Text_IO.Get_Line);
               Candidate_State.Witness := Matchings.Empty_Set;
               Witness_Length := Natural'Value (Ada.Text_IO.Get_Line);
               for I in 1 .. Witness_Length loop
                  declare
                     U : constant Big_Integer := From_String (Ada.Text_IO.Get_Line);
                     --  Mathematical left endpoint.
                     V : constant Big_Integer := From_String (Ada.Text_IO.Get_Line);
                     --  Mathematical right endpoint.
                     E : constant Edge := (U, V);
                     --  Set member decoded from the certificate.
                  begin
                     if not Matchings.Contains (Candidate_State.Witness, E) then
                        Candidate_State.Witness := Matchings.Add (Candidate_State.Witness, E);
                     end if;
                  end;
               end loop;
               begin
                  Result := Max_Bipartite_Matching (Graph);
                  Certificate := (if Control and then Mode = "certificate"
                                  then Weak_Witness (Graph, Target)
                                  else Witness_Matching (Graph));
                  if not Control and then Mode = "scalar" then
                     Check_All (Graph, 0, Matchings.Empty_Set);
                  end if;
                  Ada.Text_IO.Put_Line ("VERDICT " & Id & " true true");
               exception
                  when E : others =>
                     Ada.Text_IO.Put_Line
                       ("VERDICT " & Id & " " & Judge_IO.Failure
                          (E, (if Control and then Mode = "certificate"
                               then "judge.adb" else "max_matching.ads")));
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
--  Judge the original scalar and Skolem contracts against the finite graph domain.
