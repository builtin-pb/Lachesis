import Proofs.Kit.Realizable.Front.PollForms

/-!
# The loop reader keeps the table's guarantee

A recognized loop's poll is a load or an atomic CAS from the table, with its window and width.
-/

namespace Lachesis.Realizable.Reader

open Front Layout

/-- Relocation and loop recognition preserve the original operand facts. -/
def Checked : Instr Reg → Prop
  | .spin _ w k .. => w ≠ .sp .tmem ∧ 0 < k
  | .casSpin _ w k .. => w ≠ .sp .tmem ∧ (k = 4 ∨ k = 8)
  | i => Raw i

theorem Raw.checked {i : Instr Reg} (h : Raw i) : Checked i := by
  cases i <;> first | exact h | exact False.elim h

def Good (code : Array Stm) := ∀ s ∈ code, Output s.2

/-- Register-only lines, whether hoisted before the loop or already in
its preamble, cannot be polls. -/
private theorem hoisted {xs : List (Instr Reg)} (h : xs.all (regLine · |>.isSome)) :
    ∀ i ∈ xs, Checked i := by
  intro i hi
  have he := List.all_eq_true.mp h i hi
  cases i <;> first | exact True.intro | cases he

theorem loop_ok {code : Array Stm} {lbl labelled s is k} (good : Good code)
    (h : loopAt code lbl labelled s = some (is,k)) : ∀ i ∈ is, Checked i := by
  unfold loopAt at h
  extract_lets +onlyGivenNames at? lines? run ls pre pp post pb back at h
  clear_value back
  have read {q g o} (he : at? q = some (g,o)) : Output o := by
    unfold at? at he
    split at he
    · cases he
    · exact good _ (Array.mem_of_getElem? he)
  have hoist (qs : List Nat) : ∀ i ∈ ls qs, Checked i := by
    intro i hi
    obtain ⟨xs,mem,hi⟩ := List.mem_flatten.mp hi
    obtain ⟨q,_,hx⟩ := List.mem_filterMap.mp mem
    unfold lines? at hx
    split at hx <;> try split at hx
    all_goals cases hx
    exact hoisted (by assumption) i hi
  split at h
  swap
  · cases h
  split at h
  swap
  · cases h
  rename_i p rep nb _ qs reads d ext loop he
  have source : (∀ x ∈ qs, Checked x) ∧ ∀ body, ∀ i ∈ loop body, Checked i := by
    split at he
    · split at he
      · cases he; exact ⟨hoisted (by assumption),fun _ _ hi => Option.some.inj hi ▸ trivial⟩
      · cases he
    · rename_i hr
      cases he
      exact ⟨by simp,fun _ _ hi => Option.some.inj hi ▸ (read hr _ (.head _) : Raw _)⟩
    · rename_i hr
      cases he
      refine ⟨by simp,fun _ _ hi => ?_⟩
      have ok : Raw _ := read hr _ (.head _)
      simp only [Option.mem_def,Option.ite_none_right_eq_some,Option.some.injEq] at hi
      exact hi.2 ▸ ok
    · cases he
  split at h
  swap
  · cases h
  extract_lets +onlyGivenNames rw iter ws at h
  split at h
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at h
  obtain ⟨_,_,_,hl,rfl,_⟩ := h
  intro i hi
  simp only [List.mem_append,List.mem_singleton] at hi
  rcases hi with (hi | hi) | rfl
  · exact hoist _ i hi
  · exact source.1 i hi
  · exact source.2 _ _ hl

end Lachesis.Realizable.Reader
