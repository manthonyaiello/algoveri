-- <code>
   procedure Lower_Bound
     (Seq : Vectors.Vector; Target : Int32; Result : out Natural) is
      Low : Natural := 0;
      --  Number of elements known to precede the boundary.
      High : Natural := Vectors.Last_Index (Seq);
      --  Exclusive upper bound of the search window.
      Mid : Natural;
      --  Zero-based index tested in the current iteration.
   begin
      while Low < High loop
         pragma Loop_Variant (Decreases => High - Low);
         pragma Loop_Invariant (Low <= High);
         pragma Loop_Invariant (High <= Vectors.Last_Index (Seq));
         pragma Loop_Invariant
           (for all I in 1 .. Vectors.Last_Index (Seq) =>
              (if I <= Low then Vectors.Element (Seq, I) < Target));
         pragma Loop_Invariant
           (for all I in 1 .. Vectors.Last_Index (Seq) =>
              (if I > High then Vectors.Element (Seq, I) >= Target));
         Mid := Low + (High - Low) / 2;
         if Vectors.Element (Seq, Mid + 1) < Target then
            Low := Mid + 1;
         else
            High := Mid;
         end if;
      end loop;
      Result := Low;
   end Lower_Bound;
-- </code>
