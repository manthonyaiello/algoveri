/-! Finite decisions for byte-trie insertion. -/

namespace DiffTest

#print Node.rec
#check List.of_mem_zip
#check List.sizeOf_lt_of_mem

/-- A present enumerated child is smaller than its enclosing node. -/
theorem child_smaller (t : Node) (p : Nat × Option Node) (hp : p ∈ enumerate t.children)
    (child : Node) (hc : p.2 = some child) : sizeOf child < sizeOf t := by
  have hm := (List.of_mem_zip hp).2
  rw [hc] at hm
  have hs := List.sizeOf_lt_of_mem hm
  cases t
  simp_all [Node.children]
  omega

/-- Enumerate all stored keys as a finite set. -/
def values (t : Node) : Finset (List Int) :=
  (if t.is_end then {[]} else ∅) ∪
    (enumerate t.children).attach.foldr (fun p acc =>
      match hc : p.val.2 with
      | some child => acc ∪ (values child).image (fun s => (p.val.1 : Int) :: s)
      | none => acc) ∅
termination_by sizeOf t
decreasing_by exact child_smaller t p.val p.property child hc

/-- Check fixed array lengths and recursive pruning. -/
def valid (t : Node) : Bool :=
  decide (t.children.length = 256) && t.children.attach.all (fun c =>
    match hc : c.val with
    | some child => valid child && !is_empty_node child
    | none => true)
termination_by sizeOf t
decreasing_by
  have hm := c.property
  rw [hc] at hm
  have hs := List.sizeOf_lt_of_mem hm
  cases t
  simp_all [Node.children]
  omega

end DiffTest
