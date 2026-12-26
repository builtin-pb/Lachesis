import Kernels.MegaMoeEightGpus.GWho

/-! # What a thread itself does to global memory goes by the generic proxy -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C}

/-- No line that touches global memory reads by way of the texture proxy. -/
theorem no_nc {t : Thread k} {ρ : Valuation} {s z : State} {r : Rec} (N : Nx (env k t) ρ s r z) (hv : Valid (env k t) s r z) (h : tapG (line s.pc).2 = true) {st : List (Ev Loc)} (hst : st ∈ r.own) {b : Access Loc Empty .thread} (hb : Ev.acc b ∈ st) (v : Val) : b.op ≠ .nc v := by
  intro ho
  have ht := List.all_eq_true.1 taps_there _ (List.mem_range.2 N.lt)
  rw [h, Bool.not_true, Bool.false_or, Bool.and_eq_true, Option.isNone_iff_eq_none] at ht
  obtain ⟨g, i, hl⟩ : ∃ g i, line s.pc = (g, i) := ⟨_, _, rfl⟩
  rw [hl] at h ht
  obtain ⟨hg, -⟩ := ht
  dsimp only at h hg
  subst hg
  obtain ⟨told, pick, hv⟩ := N.step_of hl hv
  cases i with
  | ld | st | red =>
    simp only [Instr.step, loadStep, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hv
    first
      | obtain ⟨_, -, _, -, rfl, -⟩ := hv
        simp only [List.mem_singleton] at hst; subst hst
        obtain ⟨_, -, h6⟩ := List.mem_map.1 hb
        injection h6 with h6; subst h6; cases ho
      | obtain ⟨_, -, _, -, _, -, rfl, -⟩ := hv
        simp only [List.mem_singleton] at hst; subst hst
        obtain ⟨_, -, h6⟩ := List.mem_map.1 hb
        injection h6 with h6; subst h6; cases ho
      | obtain ⟨_, -, _, -, _, -, _, -, rfl, -⟩ := hv
        simp only [List.mem_singleton] at hst; subst hst
        obtain ⟨_, -, h6⟩ := List.mem_map.1 hb
        injection h6 with h6; subst h6; cases ho
  | atom =>
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hv
    obtain ⟨_, -, _, -, _, -, _, -, rfl, -⟩ := hv
    simp only [List.mem_singleton] at hst; subst hst
    simp only [List.mem_singleton, Ev.acc.injEq] at hb; subst hb; cases ho
  | spin =>
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hv
    obtain ⟨_, -, _, -, _, -, _, -, rfl, -⟩ := hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hst
    rcases hst with rfl | rfl <;> simp only [List.mem_singleton, Ev.acc.injEq] at hb <;> subst hb <;> cases ho
  | _ => cases h

namespace World
/-- A thread's own use of a byte of global memory stands in the record of a line that touches it. -/
theorem at_tap {a : W.E} {t : Thread k} {i j m o : Nat} {b : Access Loc Empty .thread} (h : W.H.ev a = .own t (t, i) j (.acc b)) (hm : W.H.IsMemOp a) (hl : W.H.In a (none, .heap m o)) :
    ∃ (rc : Rec) (st : List (Ev Loc)), (W.runs t)[i]? = some rc ∧ Valid (env k t) (W.st t i) rc (W.st t (i + 1)) ∧ tapG (line (W.st t i).pc).2 = true ∧ st ∈ rc.own ∧ Ev.acc b ∈ st := by
  rcases lands ⟨t, by simp [Exec.thOf, h]⟩ hm hl with ⟨t', i', j', a', L⟩ | ⟨t', i', ⟨-, -, ⟨i0, _, _, h1, -⟩, -⟩⟩
  · have h1 := L.ev
    rw [h] at h1
    obtain ⟨h2, h3, -, h4⟩ := Event.own.inj h1
    obtain rfl : t = t' := eq_of_heq (Sigma.mk.inj h2).2
    obtain rfl : i = i' := congrArg Prod.snd h3
    cases h4
    obtain ⟨rc, hr, hv, st, hst, hb⟩ := L.has
    obtain ⟨y, hy, -⟩ := L.at_
    refine ⟨rc, st, hr, hv, ?_, hst, hb⟩
    revert hy
    change y ∈ gtaps (line (W.st t i).pc).2 → tapG (line (W.st t i).pc).2 = true
    cases (line (W.st t i).pc).2 with
    | ld sem sp => intro hy; rcases sp with _ | sp | _ <;> first | rfl | (cases sp <;> first | rfl | cases hy) | cases hy
    | st sem sp => intro hy; rcases sp with _ | sp | _ <;> first | rfl | (cases sp <;> first | rfl | cases hy) | cases hy
    | atom sem sp => intro hy; rcases sp with _ | sp | _ <;> first | rfl | (cases sp <;> first | rfl | cases hy) | cases hy
    | red sem sp => intro hy; rcases sp with _ | sp | _ <;> first | rfl | (cases sp <;> first | rfl | cases hy) | cases hy
    | spin sem sp => intro hy; rcases sp with _ | sp | _ <;> first | rfl | (cases sp <;> first | rfl | cases hy) | cases hy
    | _ => intro hy; cases hy
  · rw [h] at h1; cases h1

end World
end Lachesis.MegaMoeEightGpus
