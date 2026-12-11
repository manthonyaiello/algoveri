with Scc_Tarjan;
package Candidate_State is
   Candidate : Scc_Tarjan.Vertex_Lists.Vector;
   --  Component candidate returned through the original function contract.
   Path : Scc_Tarjan.Paths.Sequence with Ghost;
   --  Finite connecting path returned through the original witness contract.
end Candidate_State;
--  Share finite candidates with the original SCC declarations.

with Candidate_State;
with Judge_IO;
package body Scc_Tarjan is
   function Find_Sccs (G : Graph) return Vertex_Lists.Vector is
   begin
      Judge_IO.Entered := True;
      return Candidate_State.Candidate;
   end Find_Sccs;
   --  Return the proposed partition through the original Pre and Post.

   function Witness_Path
     (G : Graph; I : Positive; U, V : Usize) return Paths.Sequence is
   begin
      return Candidate_State.Path;
   end Witness_Path;
   --  Return the finite path challenge for the selected component members.

   procedure Lemma_Maximal
     (G : Graph; I, J : Positive; P, Q : Paths.Sequence) is
   begin
      null;
   end Lemma_Maximal;
   --  Exercise the original maximality contract on connecting paths.
end Scc_Tarjan;

with Ada.Command_Line;
with Ada.Exceptions;
with Ada.Text_IO;
with Candidate_State;
with Judge_IO;
with Scc_Tarjan; use Scc_Tarjan;
with SPARK.Big_Integers; use SPARK.Big_Integers;
procedure Judge is
   Control : constant Boolean := Ada.Command_Line.Argument_Count > 0
     and then Ada.Command_Line.Argument (1) = "control";
   --  Select the forward-path postcondition variant of the maximality contract.

   procedure Weak_Maximal
     (G : Graph; I, J : Positive; P, Q : Paths.Sequence)
     with Ghost, Always_Terminates,
       Pre => Well_Formed (G) and then Size (G) <= 1000
         and then I <= Vertex_Lists.Last_Index (Find_Sccs (G))
         and then J <= Vertex_Lists.Last_Index (Find_Sccs (G))
         and then I /= J
         and then Is_Path (G, P) and then Paths.Length (Q) > 0
         and then Member (Find_Sccs (G), I, Paths.Get (P, 1))
         and then Member
           (Find_Sccs (G), J, Paths.Get (P, Paths.Last (P)))
         and then Member (Find_Sccs (G), J, Paths.Get (Q, 1))
         and then Member
           (Find_Sccs (G), I, Paths.Get (Q, Paths.Last (Q))),
       Post => Is_Path (G, P);
   --  Check the original lemma domain and validity of its forward path.

   procedure Weak_Maximal
     (G : Graph; I, J : Positive; P, Q : Paths.Sequence) is
   begin
      null;
   end Weak_Maximal;

   function Read_Row return Vertices.Vector is
      Length : constant Natural := Natural'Value (Ada.Text_IO.Get_Line);
      --  Number of vertex values in this row.
      Result : Vertices.Vector;
      --  Row assembled in storage order.
   begin
      for K in 1 .. Length loop
         Vertices.Append (Result, Usize'Value (Ada.Text_IO.Get_Line));
      end loop;
      return Result;
   end Read_Row;
   --  Read a length-prefixed vector of zero-based vertices.

   function Read_Matrix return Vertex_Lists.Vector is
      Length : constant Natural := Natural'Value (Ada.Text_IO.Get_Line);
      --  Number of stored rows.
      Result : Vertex_Lists.Vector;
      --  Nested vector assembled in storage order.
   begin
      for K in 1 .. Length loop
         Vertex_Lists.Append (Result, Read_Row);
      end loop;
      return Result;
   end Read_Matrix;
   --  Read a length-prefixed nested vector.

   function To_Path (Row : Vertices.Vector) return Paths.Sequence with Ghost;
   --  Convert a framed finite path into the original unbounded sequence type.

   function To_Path (Row : Vertices.Vector) return Paths.Sequence is
      Result : Paths.Sequence;
      --  Functional path sequence preserving row order.
   begin
      for K in 1 .. Vertices.Last_Index (Row) loop
         Result := Paths.Add (Result, Vertices.Element (Row, K));
      end loop;
      return Result;
   end To_Path;
begin
   Ada.Text_IO.Put_Line
     ("BOUNDS Usize " & Usize'Image (Usize'First) & " " & Usize'Image (Usize'Last)
      & " Natural " & Natural'Image (Natural'First) & " " & Natural'Image (Natural'Last));
   if not Ada.Text_IO.End_Of_File then
      declare
         Id : constant String := Ada.Text_IO.Get_Line;
         --  Stable case identifier.
      begin
         Judge_IO.Entered := False;
         begin
            declare
               G : constant Graph := (Adj => Read_Matrix);
               --  Directed input graph.
               Candidate : constant Vertex_Lists.Vector := Read_Matrix;
               --  Proposed ordered list of components, retaining duplicate vertices.
               Table : constant Vertex_Lists.Vector := Read_Matrix;
               --  One shortest path per ordered pair, with empty rows for unreachable pairs.

               function Route (U, V : Usize) return Vertices.Vector is
                 (Vertex_Lists.Element (Table, Natural (U) * Size (G) + Natural (V) + 1));
               --  Look up the finite path challenge for two in-range vertices.
            begin
               Candidate_State.Candidate := Candidate;
               begin
                  declare
                     Result : constant Vertex_Lists.Vector := Find_Sccs (G);
                     --  Candidate checked by the original partition and range contracts.
                     P : Paths.Sequence with Ghost;
                     --  Returned internal path or forward inter-component path.
                     Q : Paths.Sequence with Ghost;
                     --  Reverse inter-component path.
                  begin
                     for I in 1 .. Vertex_Lists.Last_Index (Result) loop
                        declare
                           C : constant Vertices.Vector := Vertex_Lists.Element (Result, I);
                           --  Current component whose internal reachability is checked.
                        begin
                           for K in 1 .. Vertices.Last_Index (C) loop
                              for L in 1 .. Vertices.Last_Index (C) loop
                                 declare
                                    U : constant Usize := Vertices.Element (C, K);
                                    --  Selected source member.
                                    V : constant Usize := Vertices.Element (C, L);
                                    --  Selected target member.
                                 begin
                                    Candidate_State.Path := To_Path (Route (U, V));
                                    P := Witness_Path (G, I, U, V);
                                 end;
                              end loop;
                           end loop;
                           for J in 1 .. Vertex_Lists.Last_Index (Result) loop
                              if I /= J then
                                 declare
                                    D : constant Vertices.Vector := Vertex_Lists.Element (Result, J);
                                    --  Distinct component checked for a condensation cycle.
                                    Forward : Vertices.Vector;
                                    --  Connecting path from any member of C to any member of D.
                                    Backward : Vertices.Vector;
                                    --  Connecting path from any member of D to any member of C.
                                 begin
                                    for K in 1 .. Vertices.Last_Index (C) loop
                                       for L in 1 .. Vertices.Last_Index (D) loop
                                          declare
                                             U : constant Usize := Vertices.Element (C, K);
                                             --  Member of the first component.
                                             V : constant Usize := Vertices.Element (D, L);
                                             --  Member of the second component.
                                             UV : constant Vertices.Vector := Route (U, V);
                                             --  Finite forward route for this endpoint pair.
                                             VU : constant Vertices.Vector := Route (V, U);
                                             --  Finite reverse route for this endpoint pair.
                                          begin
                                             if Vertices.Last_Index (UV) > 0 then
                                                Forward := UV;
                                             end if;
                                             if Vertices.Last_Index (VU) > 0 then
                                                Backward := VU;
                                             end if;
                                          end;
                                       end loop;
                                    end loop;
                                    if Vertices.Last_Index (Forward) > 0
                                      and then Vertices.Last_Index (Backward) > 0
                                    then
                                       P := To_Path (Forward);
                                       Q := To_Path (Backward);
                                       if Control then
                                          Weak_Maximal (G, I, J, P, Q);
                                       else
                                          Lemma_Maximal (G, I, J, P, Q);
                                       end if;
                                    end if;
                                 end;
                              end if;
                           end loop;
                        end;
                     end loop;
                  end;
                  Ada.Text_IO.Put_Line ("VERDICT " & Id & " true true");
               exception
                  when E : others =>
                     Ada.Text_IO.Put_Line
                       ("VERDICT " & Id & " " & Judge_IO.Failure (E, "scc_tarjan.ads"));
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
--  Exercise partition, internal path and maximality contracts on finite challenges.
