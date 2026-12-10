with Unionfind_Linkroots;
package Candidate_State is
   Candidate : Unionfind_Linkroots.Union_Find;
   --  Candidate forest returned by the contract-only body.
end Candidate_State;

with Candidate_State;
with Judge_IO;
package body Unionfind_Linkroots is
   function Link_Roots
     (UF : Union_Find; Root_I, Root_J : Usize) return Union_Find is
   begin
      Judge_IO.Entered := True;
      return Candidate_State.Candidate;
   end Link_Roots;
   --  Return the supplied candidate under the original declaration's contract.
end Unionfind_Linkroots;

with Ada.Command_Line;
with Ada.Exceptions;
with Ada.Text_IO;
with Candidate_State;
with Judge_IO;
with Unionfind_Linkroots; use Unionfind_Linkroots;
procedure Judge is
   function Read_Vector return Vectors.Sequence;
   --  Read a vector with an explicit element count.

   function Read_Vector return Vectors.Sequence is
      Count : constant Natural := Natural'Value (Ada.Text_IO.Get_Line);
      --  Number of following scalar lines.
      Result : Vectors.Sequence;
      --  Accumulated native sequence.
   begin
      for K in 1 .. Count loop
         Result := Vectors.Add (Result, Usize'Value (Ada.Text_IO.Get_Line));
      end loop;
      return Result;
   end Read_Vector;

   function Read_Forest return Union_Find;
   --  Read the stored length and both independently framed vectors.

   function Read_Forest return Union_Find is
      Length : constant Usize := Usize'Value (Ada.Text_IO.Get_Line);
      --  Declared Lean length accompanying the vectors.
      Parent : constant Vectors.Sequence := Read_Vector;
      --  Zero-based parent values in one-based storage.
      Rank : constant Vectors.Sequence := Read_Vector;
      --  Node ranks in matching storage.
   begin
      return (Parent => Parent, Rank => Rank);
   end Read_Forest;

   function Weak (UF : Union_Find; Root_I, Root_J : Usize) return Union_Find
     with Pre => Is_Valid (UF)
       and then Root_I < Usize (Vectors.Last (UF.Parent))
       and then Root_J < Usize (Vectors.Last (UF.Parent))
       and then Vectors.Get (UF.Parent, Index'Base (Root_I) + 1) = Root_I
       and then Vectors.Get (UF.Parent, Index'Base (Root_J) + 1) = Root_J,
       Post => Is_Valid (Weak'Result)
       and then Vectors.Last (Weak'Result.Parent) = Vectors.Last (UF.Parent)
       and then
         (for all K in 1 .. Vectors.Last (Weak'Result.Parent) =>
            (if Usize (K - 1) /= Root_I and then Usize (K - 1) /= Root_J
               and then Vectors.Get (UF.Parent, K) = Usize (K - 1)
             then Vectors.Get (Weak'Result.Parent, K) = Usize (K - 1)));
   --  Judge a valid, length-preserving candidate with only the root frame.

   function Weak (UF : Union_Find; Root_I, Root_J : Usize) return Union_Find is
   begin
      Judge_IO.Entered := True;
      return Candidate_State.Candidate;
   end Weak;

   Control : constant Boolean := Ada.Command_Line.Argument_Count > 0
     and then Ada.Command_Line.Argument (1) = "control";
   --  Whether the weakened contract is selected.
begin
   Ada.Text_IO.Put_Line
     ("BOUNDS Usize " & Usize'Image (Usize'First) & " " & Usize'Image (Usize'Last));
   if not Ada.Text_IO.End_Of_File then
      declare
         Id : constant String := Ada.Text_IO.Get_Line;
         --  Stable identifier for the independently framed case.
      begin
         Judge_IO.Entered := False;
         begin
            declare
               I : constant Usize := Usize'Value (Ada.Text_IO.Get_Line);
               --  First input root.
               J : constant Usize := Usize'Value (Ada.Text_IO.Get_Line);
               --  Second input root.
               UF : constant Union_Find := Read_Forest;
               --  Input forest judged by the original precondition.
               Result : Union_Find;
               --  Candidate observed after the selected contract returns.
            begin
               Candidate_State.Candidate := Read_Forest;
               begin
                  Result := (if Control then Weak (UF, I, J) else Link_Roots (UF, I, J));
                  Ada.Text_IO.Put_Line ("VERDICT " & Id & " true true");
               exception
                  when E : others =>
                     Ada.Text_IO.Put_Line
                       ("VERDICT " & Id & " " & Judge_IO.Failure
                          (E, (if Control then "judge.adb" else "unionfind_linkroots.ads")));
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
--  Judge one supplied forest under the original or weakened root-link contract.
