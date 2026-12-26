import Kernels.MegaMoeEightGpus.Short
import Kernels.MegaMoeEightGpus.Between

/-! # Every run of a program that the contract admits is short -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World

theorem wait_dom : domOk 279 [(280, 6503)] = true := by decide +kernel
theorem line279 : line 279 = (none, .asyncWait .grid) := by decide +kernel
/-- A thread that has done nothing has not come past line 279, and before it there is no loop. -/
theorem World.idle_short {k : Job} {C : Calls} {W : World k C} (P : ∀ t i, W.Past t i) (hb : ¬Begun W) (t : Thread k) : (W.runs t).length ≤ 8002 := by
  have T := W.way t
  have h0 : ∀ i < (W.runs t).length, W.pc t i ≠ 279 := fun i hi hpc => by
    have N := W.nx (List.getElem?_eq_getElem hi)
    have hl : line (W.st t i).pc = (none, .asyncWait .grid) := (congrArg line hpc).trans line279
    have hv : Valid (env k t) (W.st t i) (W.runs t)[i] (W.st t (i + 1)) := N.takes (N.valid_of hl (told := ⟨fun _ => .num 0, fun _ _ => .num 0, fun _ => none⟩) (pick := .all) rfl)
    obtain ⟨told, pick, h1⟩ := N.step_of hl hv
    simp only [Instr.step, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h1
    obtain ⟨e, he⟩ := P t (i + 1) i (Nat.lt_succ_self i) (k' := 0) (j := 0) (z := .asyncWait .grid) ((own_of (List.getElem?_eq_getElem hi)).2 (by rw [← h1.1]; rfl))
    exact hb ⟨e, t, by simp [Exec.thOf, he]⟩
  have low : ∀ K ∈ hds, cnt (W.st t) K (W.runs t).length = 0 := fun K hK => by
    by_contra h
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero h
    obtain ⟨j, h1, h2, -⟩ := T.last_visit hn
    have h3 := (by decide : ∀ K ∈ hds, within [(280, 6503)] K = true ∧ K < tlen) K hK
    have h4 := T.dom wait_dom (i := j) h1.le (by rw [h2]; exact h3.1) (by rw [h2]; exact h3.2)
    obtain ⟨n', hn'⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.1 h4)
    obtain ⟨j', h5, h6, -⟩ := T.last_visit hn'
    exact h0 j' (by omega) h6
  have h1 : sumC (W.st t) hds (W.runs t).length = 0 := by
    unfold sumC
    exact List.sum_eq_zero fun x hx => by obtain ⟨K, hK, rfl⟩ := List.mem_map.1 hx; exact low K hK
  have h2 := T.ranked
  rw [h1] at h2; omega

/-- **A run ends** (`Rest.short`): one number bounds the records of every thread, of writers and kernels, in every run whose kernels were told right. -/
theorem Run.short : ∃ n, ∀ {S : Launches} {C : Calls} (X : Run S C), S.prog.Executes X.all X.H →
    X.Each (fun W => Sums W ∧ CountsRead W ∧ Opened W) → ∀ t, (X.all t).length ≤ n := by
  obtain ⟨n, hn⟩ := World.short
  refine ⟨n + 8002, fun {S C} X hx H t => ?_⟩
  obtain ⟨κ, t⟩ := t
  rcases launch_cases κ.val with hk | hk
  · obtain ⟨z, hz⟩ := X.issues ⟨κ, t⟩
    have := (X.writer_goes hk (Nat.mod_lt _ (by decide)) t hz fun i _ _ _ _ h => hx.own_event h).2
    have h2 : lead (callOf κ.val) ≤ 2 := by unfold lead; split <;> omega
    omega
  · have h : Setup ⟨S, κ⟩ C := Run.ksetup (X := X) hk (Nat.mod_lt _ (by decide))
    by_cases hb : Begun (X.at (k := ⟨S, κ⟩) h)
    swap
    · exact (World.idle_short (W := X.at (k := ⟨S, κ⟩) h) (fun t i m _ => (X.at (k := ⟨S, κ⟩) h).done_of hx t m) hb t).trans (Nat.le_add_left _ _)
    obtain ⟨h1, h2, h3⟩ := H κ h hb
    have := hn (X.at (k := ⟨S, κ⟩) h) h1 h2 h3 (fun t i m _ => (X.at (k := ⟨S, κ⟩) h).done_of hx t m) t
    exact this.trans (Nat.le_add_right _ _)
end Lachesis.MegaMoeEightGpus
