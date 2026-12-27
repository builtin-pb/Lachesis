import Kernels.SparseAttention.SoftProgram

/-! # A straight section of an action tree

The elected issuer follows its precomputed schedule without meetings.
All effects remain on the observed records. A position in the schedule
determines the action regardless of its replies and numerical choices. -/

namespace Lachesis.SparseAttention.Tree
open Front

inductive Flat : Tree → Tree → Nat → Prop
  | nil {q} : Flat q q 0
  | step {a : Action} {q e n} (h : a.meets = 0) (tail : Flat q e n) :
      Flat (.ask a fun _ _ => q) e (n+1)

/-- Inspect the action only. For a flat section replies do not affect
this projection. -/
def node : Tree → Nat → Tree
  | .done, _ => .done
  | .ask a _, 0 => .ask a fun _ _ => .done
  | .ask _ f, j+1 => node (f .all ⟨fun _ => 0,fun _ _ _ => none⟩) j

namespace Flat
variable {q r e : Tree} {l k i m n : Nat} {xs : List Item}

theorem join (first : Flat q r l) (last : Flat r e k) : Flat q e (l+k) := by
  induction first with
  | nil => rw [Nat.zero_add]; exact last
  | step h _ ih => rw [Nat.succ_add]; exact .step h (ih last)

theorem at_end (h : Flat q e l) (i : Nat) : node q (l+i) = node e i := by
  induction h with
  | nil => rw [Nat.zero_add]
  | step _ _ ih => rw [Nat.succ_add,node]; exact ih

theorem take (h : Flat q e l) (tr : Trace m q xs n .done) :
    ∃ pre ys, xs = pre ++ ys ∧ pre.length = l ∧
      (∀ i < l, Soft.Site pre i m (node q i)) ∧ Trace m e ys n .done := by
  induction h generalizing xs with
  | nil => exact ⟨[],xs,rfl,rfl,by simp,tr⟩
  | @step a q e j no _ ih =>
    obtain ⟨x,xs,rfl,obs,tr⟩ := tr.uncons
    rw [no,Nat.add_zero] at tr
    obtain ⟨pre,ys,rfl,len,sites,tr⟩ := ih tr
    refine ⟨x::pre,ys,rfl,by rw [List.length_cons,len],?_,tr⟩
    rintro (_|i) hi
    · exact ⟨x,rfl,obs,trivial⟩
    · exact (sites i (by omega)).after [x] (by rw [List.length_singleton]; omega)

end Flat
end Lachesis.SparseAttention.Tree
