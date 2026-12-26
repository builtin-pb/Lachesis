import Kernels.MegaMoeEightGpus.PutT
import Kernels.MegaMoeEightGpus.GWho
import Kernels.MegaMoeEightGpus.ReadB
import Kernels.MegaMoeEightGpus.Polls
import Kernels.MegaMoeEightGpus.Out
import Kernels.MegaMoeEightGpus.OwedT

/-!
# Where a kernel stores, whatever its threads were told

A line that writes global memory writes in the rank's own buffer, or, at a few lines, in any rank's, between fixed offsets (`Site_`, `World.site_any`). So a launch never stores where the writers do, and in another rank's buffer only where ranks share (`World.stores`). -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World Iv

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C}

/-! ## The numbers of the table -/

theorem textG_ok : (textG.all givenOk) = true := by decide +kernel

/-- A number that a thread has from a line, if it is in its range there, always is. -/
theorem always {v : Nat} {r : Iv} (hv : 5 ≤ v ∧ v < 100000) (h0 : InIv (starts k C t) 0 r) (h : ∀ j < (W.runs t).length, W.Past t (j + 1) → W.pc t j = (v - 100) / 8 → InIv (starts k C t) (W.ρ t (j + 1) v) r) : ∀ i ≤ (W.runs t).length, W.Past t i → InIv (starts k C t) (W.ρ t i v) r := by
  intro i
  induction i with
  | zero => intro _ _; rw [zero_at W t hv.1]; exact h0
  | succ j ih =>
    intro hj hp
    by_cases hc : W.ρ t (j + 1) v = W.ρ t j v
    · rw [hc]; exact ih (Nat.le_of_lt hj) (hp.mono (Nat.le_succ j))
    · obtain ⟨c1, c2, -⟩ := ans_change W hj hv.2 hc
      exact h j hj hp (by unfold ans at c1 c2; omega)

theorem zero_in {x : Nat × Iv} (h : givenOk x = true) (hs : Setup k C) {t : Thread k} : InIv (starts k C t) 0 x.2 := by
  unfold givenOk at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_dec, ble_dec, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, -⟩ := h
  refine ⟨0, 0, ?_, Nat.ModEq.rfl, by omega, Nat.zero_le _, by rw [h3]⟩
  rcases h1 with h1 | h1 <;> rw [h1]
  · rfl
  · exact ⟨k.r, hs.gpu, by rw [Nat.add_sub_cancel_left, Nat.mod_self]⟩
/-- What is given in its ranges is in them. -/
theorem given_in {G : List (Nat × Iv)} (hG : (G.all givenOk) = true) {t : Thread k} : ∀ i ≤ (W.runs t).length, Given W G t i → ∀ x ∈ G, InIv (starts k C t) (W.ρ t i x.1) x.2 := by
  intro i
  induction i with
  | zero =>
    intro _ _ x hx
    have h := List.all_eq_true.1 hG x hx
    have h5 : 5 ≤ x.1 := by unfold givenOk at h; simp only [Bool.and_eq_true, ble_dec, decide_eq_true_eq] at h; exact h.2
    rw [zero_at W t h5]; exact zero_in h W.set
  | succ j ih =>
    intro hj hg x hx
    by_cases hc : W.ρ t (j + 1) x.1 = W.ρ t j x.1
    · rw [hc]; exact ih (Nat.le_of_lt hj) (fun m hm => hg m (by omega)) x hx
    · exact hg j (Nat.lt_succ_self j) x hx hc

/-- A line that reckons a number in a range gives one. -/
theorem raw_in {T : List (Nat × Iv)} {t : Thread k} {j p : Nat} {r : Iv} (hj : j < (W.runs t).length) (hp : W.Past t j) (hpc : W.pc t j = p) (hl : 118 ≤ p ∧ p < 6503) (hT : ∀ x ∈ T, InIv (starts k C t) (W.ρ t j x.1) x.2) (h : (match raw p with | some t => (rngAt T p [] t).any (·.le r) | none => false) = true) :
    InIv (starts k C t) (W.ρ t (j + 1) (ans p 0)) r := by
  split at h
  swap
  · cases h
  rename_i tm htm
  obtain ⟨y, h1, h2⟩ := (Option.any_eq_true _ _).1 h
  subst hpc
  have N := W.nx (List.getElem?_eq_getElem hj)
  have e1 := raw_ok N htm
  rw [ans_is W hj (by unfold ans; omega) ⟨le_rfl, by unfold ans; omega⟩, Nat.sub_self]
  change InIv _ (((Instr.dsts (line (W.st t j).pc).2)[0]?.bind (W.st t (j + 1)).regs).getD 0) _
  rw [e1]
  exact le_ok ((known hj hp hl (fun _ _ => rfl) (fit hj.le hp (by omega)).1.small hT).at_ (starts_ok W t) (by simp) h1) h2

/-- **The numbers of the table are in their ranges**, whatever the thread was told. -/
theorem put_in {t : Thread k} {i : Nat} (hi : i ≤ (W.runs t).length) (hp : W.Past t i) : ∀ x ∈ putG, InIv (starts k C t) (W.ρ t i x.1) x.2 := by
  have z0 : ∀ {n}, InIv (starts k C t) 0 ⟨0, 0, n, 1, 0⟩ := fun {n} => upto_ok (starts_ok W t) (Nat.zero_le n)
  have h1 : ∀ i ≤ (W.runs t).length, W.Past t i → InIv (starts k C t) (W.ρ t i 5292) ⟨0, 0, 639, 1, 0⟩ := always (by decide) z0 fun j hj hp hpc =>
    raw_in (T := []) (p := 649) hj (hp.mono (Nat.le_succ j)) hpc (by decide) (by simp) ring_ok.1
  have h2 : ∀ i ≤ (W.runs t).length, W.Past t i → InIv (starts k C t) (W.ρ t i 5692) ⟨0, 0, 262143, 1, 0⟩ := always (by decide) z0 fun j hj hp hpc =>
    raw_in (T := [(5292, ⟨0, 0, 639, 1, 0⟩)]) (p := 699) hj (hp.mono (Nat.le_succ j)) hpc (by decide) (fun x hx => by rw [List.mem_singleton] at hx; subst hx; exact h1 j hj.le (hp.mono (Nat.le_succ j))) ring_ok.2
  have h3 : ∀ i ≤ (W.runs t).length, W.Past t i → InIv (starts k C t) (W.ρ t i 27612) ⟨0, 0, 4294967295, 1, 0⟩ := always (by decide) z0 fun j hj hp hpc => by
    obtain ⟨n, u, iu, -, -, -, -, -, -, -, T, tm, -, -, h⟩ := word_got (p := 3439) (x := 4) (m := 1) (a := 144544) (by decide) hj hp hpc (by decide) (by decide) loads3438.2.1
    change InIv _ (W.ρ t (j + 1) (ans 3439 0)) _
    rw [h]; exact upto_ok (starts_ok W t) (by omega)
  intro x hx
  rcases List.mem_append.1 hx with hx | hx
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact h1 i hi hp
    · exact h2 i hi hp
    · exact h3 i hi hp
    · exact upto_ok (starts_ok W t) (last_unit i hi hp).1
  · exact given_in textG_ok i hi (owed_text hi hp) x hx

/-! ## The places -/

/-- Address `v` is `n` bytes between `lo` and `hi` of the rank's own buffer (`b = 1`) or of some rank's (`b = 4`). -/
def Site_ (k : Job) (C : Calls) (b lo hi v n : Nat) : Prop := ∃ q < 8, (b = 1 → q = k.r) ∧ ∃ z, v = C.buffer k.r q + z ∧ lo ≤ z ∧ z + n ≤ hi

theorem site_of {t : Thread k} {v b lo hi n : Nat} (hn : n ≤ hi) (hb : b = 1 ∨ b = 4) (hs : Setup k C) (h : InIv (starts k C t) v ⟨b, lo, hi - n, 1, 0⟩) : Site_ k C b lo hi v n := by
  obtain ⟨s, z, h1, h2, h3, h4, -⟩ := h
  have h3 : lo ≤ z := h3
  have h4 : z ≤ hi - n := h4
  change v ≡ s + z [MOD wrap b] at h2
  rw [show wrap b = 0 by rcases hb with rfl | rfl <;> exact wrap_off (by decide) (by decide), Nat.modEq_zero_iff] at h2
  rcases hb with rfl | rfl
  · exact ⟨k.r, hs.gpu, fun _ => rfl, z, by rw [h2, show s = _ from h1], h3, by omega⟩
  · obtain ⟨q, hq, rfl⟩ := h1
    exact ⟨q, hq, fun h => absurd h (by decide), z, h2, h3, by omega⟩

/-- **A line of the table stores between its offsets.** -/
theorem put_at {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) {x : Nat × Nat × Nat × Nat} (hx : x ∈ putL) (hpc : W.pc t i = x.1) {y : Src Nat × Nat} (hy : y ∈ gtaps (line (W.pc t i)).2) {v : Nat} (hv : (W.st t i).val (env k t) y.1 = some v) : Site_ k C x.2.1 x.2.2.1 x.2.2.2 v y.2 := by
  have ok := List.all_eq_true.1 puts_ok x hx
  unfold putOk at ok
  simp only [Bool.and_eq_true, Bool.or_eq_true, ble_dec, beq_dec, decide_eq_true_eq, List.all_eq_true] at ok
  obtain ⟨⟨h118, hb⟩, h1⟩ := ok
  obtain ⟨h2, h3⟩ := h1 y (hpc ▸ hy)
  obtain ⟨tm, h4, h5⟩ := (Option.any_eq_true _ _).1 h3
  obtain ⟨r, h6, h7⟩ := (Option.any_eq_true _ _).1 h5
  have N := W.nx (List.getElem?_eq_getElem hi)
  have hlt : W.pc t i < 6503 := by
    rw [hpc]; exact (by decide : ∀ x ∈ putL, x.1 < 6503) x hx
  have hv' := rd_ok N.win N.lt32 N.on.2 (by rw [show (W.st t i).pc = x.1 from hpc]; exact h4)
  rw [hv] at hv'
  have K := known (T := putG) hi hp ⟨by omega, hlt⟩ (fun _ _ => rfl) (fit hi.le hp (by omega)).1.small (put_in hi.le hp)
  rw [hpc] at K
  rw [Option.some.inj hv']
  exact site_of h2 hb W.set (le_ok (K.at_ (starts_ok W t) (by simp) h6) h7)
end Lachesis.MegaMoeEightGpus
