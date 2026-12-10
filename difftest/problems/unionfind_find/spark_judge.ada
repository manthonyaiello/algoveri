with Unionfind_Find;
package Candidate_State is
   Candidate : Unionfind_Find.Union_Find;
   --  Candidate forest supplied by the case decoder.
   Root : Unionfind_Find.Usize := 0;
   --  Candidate representative supplied by the case decoder.
end Candidate_State;
--  Share the candidate forest and representative with the tested body.

with Candidate_State;
with Judge_IO;
package body Unionfind_Find is
   procedure Find (UF : in out Union_Find; I : Usize; Root : out Usize) is
   begin
      Judge_IO.Entered := True;
      UF := Candidate_State.Candidate;
      Root := Candidate_State.Root;
   end Find;
   --  Return the case's candidate forest and representative.
end Unionfind_Find;

with Ada.Command_Line;
with Ada.Exceptions;
with Ada.Text_IO;
with Unionfind_Find; use Unionfind_Find;
with Candidate_State;
with Judge_IO;
procedure Judge is
   pragma Unevaluated_Use_Of_Old (Allow);
   use type Usize;
   use type Vectors.Sequence;

   function Read_Vector return Vectors.Sequence is
      Size : constant Index'Base := Index'Base'Value (Ada.Text_IO.Get_Line);
      --  Number of stored natural values.
      Result : Vectors.Sequence;
      --  One-based vector under construction.
   begin
      for J in 1 .. Size loop
         Result := Vectors.Add (Result, Usize'Value (Ada.Text_IO.Get_Line));
      end loop;
      return Result;
   end Read_Vector;
   --  Decode one length-prefixed vector.

   function Read_Forest return Union_Find is
      Parent : constant Vectors.Sequence := Read_Vector;
      --  Parent vector preceding the rank vector.
      Rank : constant Vectors.Sequence := Read_Vector;
      --  Rank vector paired with the parent vector.
   begin
      return (Parent => Parent, Rank => Rank);
   end Read_Forest;
   --  Decode independently sized parent and rank vectors.

   procedure Weak (UF : in out Union_Find; I : Usize; Root : out Usize)
     with Pre => Is_Valid (UF)
       and then I < Usize (Vectors.Last (UF.Parent)),
       Post => Is_Valid (UF)
         and then Vectors.Last (UF.Parent) = Vectors.Last (UF'Old.Parent)
         and then UF.Rank = UF'Old.Rank;
   --  Judge preserved validity, length and ranks with unrestricted representatives.

   procedure Weak (UF : in out Union_Find; I : Usize; Root : out Usize) is
   begin
      Judge_IO.Entered := True;
      UF := Candidate_State.Candidate;
      Root := Candidate_State.Root;
   end Weak;

   Control : constant Boolean := Ada.Command_Line.Argument_Count > 0
     and then Ada.Command_Line.Argument (1) = "control";
   --  Whether to apply the weakened contract.
begin
   Ada.Text_IO.Put_Line
     ("BOUNDS Usize " & Usize'Image (Usize'First) & " " & Usize'Image (Usize'Last)
      & " Length 0 " & Index'Image (Index'Last));
   if not Ada.Text_IO.End_Of_File then
      declare
         Id : constant String := Ada.Text_IO.Get_Line;
         --  Stable identifier of this candidate.
      begin
         Judge_IO.Entered := False;
         begin
            declare
               I : constant Usize := Usize'Value (Ada.Text_IO.Get_Line);
               --  Queried zero-based node index.
               UF : Union_Find := Read_Forest;
               --  Forest passed to the original contract.
               Root : Usize;
               --  Representative returned by the tested body.
            begin
               Candidate_State.Root := Usize'Value (Ada.Text_IO.Get_Line);
               Candidate_State.Candidate := Read_Forest;
               begin
                  if Control then
                     Weak (UF, I, Root);
                  else
                     Find (UF, I, Root);
                  end if;
                  Ada.Text_IO.Put_Line ("VERDICT " & Id & " true true");
               exception
                  when E : others =>
                     Ada.Text_IO.Put_Line
                       ("VERDICT " & Id & " " & Judge_IO.Failure
                          (E, (if Control then "judge.adb" else "unionfind_find.ads")));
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
--  Compare a candidate lookup with the original or weakened contract.
