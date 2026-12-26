import Kernels.TopkMask.Bar

/-! # Instructions after a failed barrier

A complete list built by concatenation may have actions after a failed
barrier. Keep the shorter script and its positions. A strict cut leaves
a failure in the shorter list, so a completed failure-free run uses the
entire concatenation. -/

namespace Lachesis.TopkMask
open Front

abbrev Actions := List (Nat × Record)

def Cut (xs ys : Actions) : Prop :=
  xs <+: ys ∧ (xs = ys ∨ ∃ pc r, (pc,r) ∈ xs ∧ r.own[1]? = some [.fail])

namespace Cut
variable {xs ys zs : Actions}

theorem refl (xs : Actions) : Cut xs xs := ⟨⟨[], List.append_nil _⟩, .inl rfl⟩

theorem front (pre : Actions) (h : Cut xs ys) : Cut (pre ++ xs) (pre ++ ys) := by
  obtain ⟨⟨s,rfl⟩,h⟩ := h
  refine ⟨⟨s,List.append_assoc ..⟩, ?_⟩
  rcases h with e|⟨pc,r,hr,hf⟩
  · exact .inl (congrArg (pre ++ ·) e)
  · exact .inr ⟨pc,r,List.mem_append_right pre hr,hf⟩

theorem trans (h : Cut xs ys) (g : Cut ys zs) : Cut xs zs := by
  refine ⟨h.1.trans g.1, ?_⟩
  rcases h.2 with rfl|bad
  · exact g.2
  · exact .inr bad

theorem exact_of_clean (h : Cut xs ys) (clean : ∀ pc r, (pc,r) ∈ xs → r.own[1]? ≠ some [.fail]) :
    xs = ys := by
  rcases h.2 with e|⟨pc,r,hr,hf⟩
  · exact e
  · exact (clean pc r hr hf).elim

end Cut

namespace Bar
variable {S : Launches}

def item (t : S.Thread) (pc m : Nat) (v : Told) : Actions :=
  [(pc, if agrees pc v then arrival (S.prog.env t) pc m v else failed (S.prog.env t) pc m v)]

theorem cut (t : S.Thread) (pc m : Nat) (tail : Route) (o : Replies) :
    Cut (sync (S.prog.env t) pc tail m o)
      (item t pc m (o 0).1 ++ tail (m+1) (fun i => o (i+1))) := by
  by_cases h : agrees pc (o 0).1 = true
  · simp only [sync, Script.ask, h, ↓reduceIte, item]
    exact Cut.refl _
  · simp only [sync, Script.ask, h, item]
    exact ⟨⟨_,rfl⟩,.inr ⟨pc,_,List.mem_cons_self,rfl⟩⟩

end Bar
end Lachesis.TopkMask
#print axioms Lachesis.TopkMask.Bar.cut

namespace Lachesis.TopkMask

/-- Locate variable-size blocks, including the first vector store
of four keys versus each subsequent group of four scalar stores. -/
theorem positions {α : Type} (f : Nat → List α) (pos : Nat → Nat) (n : Nat)
    (zero : pos 0 = 0) (more : ∀ j, pos (j+1) = pos j + (f j).length) :
    let xs := (List.range n).flatMap f
    xs.length = pos n ∧
    (∀ j < n, ∀ e < (f j).length, xs[pos j + e]? = (f j)[e]?) ∧
    (∀ i < xs.length, ∃ j < n, ∃ e < (f j).length, i = pos j + e) := by
  induction n with
  | zero => simp [zero]
  | succ n ih =>
    obtain ⟨size, lookup, cover⟩ := ih
    dsimp only
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    refine ⟨by rw [List.length_append, size, more], ?_, ?_⟩
    · intro j hj e he
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with h | rfl
      · have lt : pos j + e < ((List.range n).flatMap f).length := by
          exact (List.getElem?_eq_some_iff.mp
            ((lookup j h e he).trans (List.getElem?_eq_getElem he))).1
        rw [List.getElem?_append_left lt, lookup j h e he]
      · rw [List.getElem?_append_right (by omega), size, Nat.add_sub_cancel_left]
    · intro i hi
      by_cases h : i < ((List.range n).flatMap f).length
      · obtain ⟨j, hj, e, he, eq⟩ := cover i h
        exact ⟨j, by omega, e, he, eq⟩
      · rw [List.length_append] at hi
        exact ⟨n, by omega, i - pos n, by omega, by omega⟩

/-- Concatenating pieces of variable length preserves both indexing
and order. A piece can be empty. -/
def blockStart (seg : Nat → Actions) (i : Nat) := ((List.range i).flatMap seg).length

theorem block_succ (seg : Nat → Actions) (i : Nat) :
    blockStart seg (i+1) = blockStart seg i + (seg i).length := by
  simp [blockStart, List.range_succ]

theorem block_mono (seg : Nat → Actions) : Monotone (blockStart seg) :=
  monotone_nat_of_le_succ fun i => by rw [block_succ]; omega

theorem block_lt (seg : Nat → Actions) {i n j : Nat} (hi : i < n) (hj : j < (seg i).length) :
    blockStart seg i + j < blockStart seg n := by
  have := block_mono seg (show i+1 ≤ n from hi)
  rw [block_succ] at this
  omega

theorem block_get (seg : Nat → Actions) {i n j : Nat} (hi : i < n) (hj : j < (seg i).length) :
    ((List.range n).flatMap seg)[blockStart seg i + j]? = (seg i)[j]? := by
  exact (positions seg (blockStart seg) n rfl (block_succ seg)).2.1 i hi j hj

theorem block_position (seg : Nat → Actions) {n k : Nat} {x : Nat × Record}
    (h : ((List.range n).flatMap seg)[k]? = some x) :
    ∃ i < n, ∃ j, k = blockStart seg i + j ∧ (seg i)[j]? = some x := by
  have hk := (List.getElem?_eq_some_iff.mp h).1
  obtain ⟨i,hi,j,hj,rfl⟩ := (positions seg (blockStart seg) n rfl (block_succ seg)).2.2 k hk
  exact ⟨i,hi,j,rfl,(block_get seg hi hj).symm.trans h⟩

end Lachesis.TopkMask
#print axioms Lachesis.TopkMask.block_position
