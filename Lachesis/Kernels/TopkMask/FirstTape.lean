import Kernels.TopkMask.Tape
import Kernels.TopkMask.Entry

/-! # The stream dependency and the fixed parameter reads -/

namespace Lachesis.TopkMask.Entry
open Front

variable {S : Launches} (t : S.Thread)

noncomputable def argument (pc j : Nat) : Actions :=
  match text.program.params[j]? with
  | some p => [(pc, paramRecord t p (.num (S.launches[t.1].ℓ.arg j)))]
  | none => []

theorem param_eq (pc j : Nat) (tail : Route) (m : Nat) (o : Replies) :
    param t pc j tail m o = argument t pc j ++ tail m o := by
  dsimp only [param,argument]
  cases text.program.params[j]? <;> rfl

theorem argument_mem {pc j a : Nat} {r : Record} (h : (a,r) ∈ argument t pc j) :
    ∃ p, text.program.params[j]? = some p ∧ a = pc ∧
      r = paramRecord t p (.num (S.launches[t.1].ℓ.arg j)) := by
  unfold argument at h
  split at h
  · rename_i p hp
    exact ⟨p,hp,Prod.mk.inj (List.mem_singleton.mp h)⟩
  · contradiction

noncomputable def initial : Nat → Actions
  | 0 => []
  | n+1 =>
    let i := 7-n
    argument t i (if i < 3 then i else i+1) ++ initial n

theorem params_eq (n : Nat) (tail : Route) (m : Nat) (o : Replies) :
    params t tail n m o = initial t n ++ tail m o := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [params, param_eq, initial, ih, List.append_assoc]

noncomputable def first : Actions :=
  (if t.1.val = 0 then [] else [(Site.length,⟨[[.asyncWait .start]],[]⟩)]) ++ initial t 8

theorem start_eq (tail : Route) (m : Nat) (o : Replies) :
    start t tail m o = first t ++ tail m o := by
  dsimp only [start,first]
  split <;> simp [Script.put, params_eq]

theorem first_mem {pc : Nat} {r : Record} (h : (pc,r) ∈ first t) :
    (0 < t.1.val ∧ pc = Site.length ∧ r = ⟨[[.asyncWait .start]],[]⟩) ∨
    ∃ j p, text.program.params[j]? = some p ∧ r = paramRecord t p (.num (S.launches[t.1].ℓ.arg j)) := by
  rcases List.mem_append.mp h with h|h
  · split at h
    · contradiction
    · exact .inl ⟨by omega,Prod.mk.inj (List.mem_singleton.mp h)⟩
  · right
    generalize 8 = n at h
    induction n with
    | zero => simp [initial] at h
    | succ n ih =>
      rw [initial] at h
      rcases List.mem_append.mp h with h|h
      · obtain ⟨p,hp,_,hr⟩ := argument_mem t h
        exact ⟨_,p,hp,hr⟩
      · exact ih h

end Lachesis.TopkMask.Entry
#print axioms Lachesis.TopkMask.Entry.first_mem
