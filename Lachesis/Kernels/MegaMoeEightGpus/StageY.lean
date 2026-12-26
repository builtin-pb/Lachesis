import Kernels.MegaMoeEightGpus.StageJ
import Proofs.Kit.Cut

/-! # The accumulators' words keep their ring's rules -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World Exec.Ring2

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C}
namespace World

theorem wait_of {t : Thread k} {i : Nat} {rc : Rec} (hi : i < (W.runs t).length) (hd : W.Done t i) (hr : (W.runs t)[i]? = some rc) {u : List (Ev Loc)} {l : List Loc} {o : Rd} {sc : Scope} {c : Cond} {v : Val} (hrc : rc = ⟨[u, [.acc ⟨l, .read (.strong o sc) (.wait c) v⟩]], []⟩) : ∃ q, W.H.ev q = .own t (t, i) 1 (.acc ⟨l, .read (.strong o sc) (.wait c) v⟩) :=
  hd ((own_of hr).2 (by rw [hrc]; rfl) : ownAt W.X.all t i 1 0 = some _)

/-- **A lane's wait for the accumulator of round `n`**, for a lane that has come to more. -/
theorem epi_there (TN : Sums W) {t : Thread k} {i j n : Nat} {e : W.E} {y : Ev Loc} (he : W.H.ev e = .own t (t, i) j y) (hn : n < cnt (W.st t) 3458 i) :
    ∃ (jq : Nat) (q : W.E) (v : Val), jq < i ∧ W.pc t jq = 3458 ∧ rnd W t jq = n + 1 ∧ W.H.ev q = .own t (t, jq) 1 (.acc ⟨mb k t.1 (229568 + 8 * (n % 2)), .read (.strong .acquire .cta) (.wait (.parity ((n / 2 + 1) % 2 == 0))) v⟩) ∧ (accP W).wait ⟨true, t.1, n % 2⟩ (n / 2 + 1) q := by
  have hil : i < (W.runs t).length := by obtain ⟨i', n, rc, h1, h2, -⟩ := own_pos he; cases h1; exact (List.getElem?_eq_some_iff.1 h2).1
  have hp : W.Past t i := past_of he
  obtain ⟨jq, h1, h2, h3⟩ := (W.way t).nth hn
  have h2 : W.pc t jq = 3458 := h2
  have hjl : jq < (W.runs t).length := by omega
  have hr := List.getElem?_eq_getElem hjl
  have hpq := hp.mono h1.le
  obtain ⟨n', u0, u1, h4, h5⟩ := (acc_wait hjl hpq hr (acc_steps hjl hpq (by simp [h2]))).1 h2
  obtain ⟨-, -, hK, -⟩ := acc_role (p := 3458) (.head _) hjl hpq h2
  have e1 := (W.way t).pot acE hjl.le (show W.pc t jq < tlen by rw [h2]; decide) (a := 1) (by rw [show (W.st t jq).pc = 3458 from h2]; decide)
  simp only [weigh, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at e1
  have h6 : rnd W t jq = cnt (W.st t) 3436 jq := by unfold rnd; rw [hK]; rfl
  obtain rfl : n' = n := by omega
  obtain ⟨q, hq⟩ := wait_of hjl (hp jq h1) hr h5
  exact ⟨jq, q, u1, h1, h2, h4, hq, acc_wfull.2 ⟨by omega, t, jq, n', _, _, u1, hjl, rfl, rfl, ⟨h2, h4, rfl⟩, hq⟩⟩

/-- **The matrix unit's wait before round `n`**, for a lane that has come to more. -/
theorem mm_there (TN : Sums W) {t : Thread k} {i j n : Nat} {e : W.E} {y : Ev Loc} (he : W.H.ev e = .own t (t, i) j y) (hn : n < cnt (W.st t) 2138 i) :
    ∃ (jq : Nat) (q : W.E) (v : Val), jq < i ∧ W.pc t jq = 2138 ∧ rnd W t jq = n + 1 ∧ W.H.ev q = .own t (t, jq) 1 (.acc ⟨mb k t.1 (229584 + 8 * (n % 2)), .read (.strong .relaxed .cluster) (.wait (.parity (n / 2 % 2 == 0))) v⟩) ∧ (accP W).wait ⟨false, t.1, n % 2⟩ (n / 2) q := by
  have hil : i < (W.runs t).length := by obtain ⟨i', n, rc, h1, h2, -⟩ := own_pos he; cases h1; exact (List.getElem?_eq_some_iff.1 h2).1
  have hp : W.Past t i := past_of he
  obtain ⟨jq, h1, h2, h3⟩ := (W.way t).nth hn
  have h2 : W.pc t jq = 2138 := h2
  have hjl : jq < (W.runs t).length := by omega
  have hr := List.getElem?_eq_getElem hjl
  have hpq := hp.mono h1.le
  obtain ⟨n', u0, u1, h4, h5⟩ := (acc_wait hjl hpq hr (acc_steps hjl hpq (by simp [h2]))).2 (.inl h2)
  obtain ⟨-, -, hK, -⟩ := acc_role (p := 2138) (.tail _ (.head _)) hjl hpq h2
  have e1 := (W.way t).pot mmB hjl.le (show W.pc t jq < tlen by rw [h2]; decide) (a := 1) (by rw [show (W.st t jq).pc = 2138 from h2]; decide)
  simp only [weigh, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at e1
  have h6 : rnd W t jq = cnt (W.st t) 2099 jq := by unfold rnd; rw [hK]; rfl
  have h4 : rnd W t jq = n' + 1 := by rcases h4 with h4 | h4 <;> [exact h4.2; (rw [h2] at h4; cases h4.1)]
  obtain rfl : n' = n := by omega
  obtain ⟨q, hq⟩ := wait_of hjl (hp jq h1) hr h5
  exact ⟨jq, q, u1, h1, h2, h4, hq, acc_wempty.2 ⟨by omega, t, jq, n', _, _, u1, hjl, rfl, rfl, ⟨.inl ⟨h2, h4⟩, rfl⟩, hq⟩⟩

/-- How many of these waits a thread has behind it at the lines of its round. -/
theorem epi_cnt {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) : (W.pc t i ∈ backL → cnt (W.st t) 3458 i = rnd W t i) ∧ (W.pc t i = 3458 → cnt (W.st t) 3458 i + 1 = rnd W t i) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have hL : (W.pc t i, 144545, epL) ∈ accLp := List.mem_append_right _ (List.mem_map.2 ⟨_, h, rfl⟩)
    obtain ⟨-, -, hK, -⟩ := acc_role hL hi hp rfl
    have e1 := (W.way t).pot acE hi.le ((by decide : ∀ p ∈ backL, p < tlen) _ h) (a := 0) ((by decide : ∀ p ∈ backL, tab [(0, 286, 0), (1088, 1095, 0), (1102, 1107, 0), (3249, 3256, 0), (3257, 3437, 0), (3437, 3459, 1), (3459, 5767, 0), (6492, 6502, 0)] p = some (0 : Int)) _ h)
    simp only [weigh, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at e1
    unfold rnd; rw [hK]; change _ = cnt _ 3436 i; omega
  · obtain ⟨-, -, hK, -⟩ := acc_role (p := 3458) (.head _) hi hp h
    have e1 := (W.way t).pot acE hi.le (show W.pc t i < tlen by rw [h]; decide) (a := 1) (by rw [show (W.st t i).pc = 3458 from h]; decide)
    simp only [weigh, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at e1
    unfold rnd; rw [hK]; change _ = cnt _ 3436 i; omega
theorem mm_cnt {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hw : wp t = 6 ∧ rk t = 0) : (2139 ≤ W.pc t i ∧ W.pc t i < 2377 → cnt (W.st t) 2138 i = rnd W t i) ∧ (W.pc t i = 2138 ∨ W.pc t i = 2389 → cnt (W.st t) 2138 i + 1 = rnd W t i) := by
  have hK : (lp t).K = 2099 := by unfold lp; rw [hw.1, hw.2]; rfl
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have e1 := (W.way t).pot mmB hi.le (show W.pc t i < tlen by unfold tlen; omega) (a := 0) (by
      have h1 : (W.st t i).pc = W.pc t i := rfl
      rw [h1]
      simp only [tab, Bool.cond_eq_ite, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq]
      split_ifs <;> first | rfl | (exfalso; omega))
    simp only [weigh, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at e1
    unfold rnd; rw [hK]; omega
  · have e1 := (W.way t).pot mmB hi.le (show W.pc t i < tlen by unfold tlen; omega) (a := 1) (by rcases h with h | h <;> rw [show (W.st t i).pc = _ from h] <;> decide)
    simp only [weigh, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at e1
    unfold rnd; rw [hK]; omega

/-! ## The updates -/

theorem seatE_lt (W : World k C) {t : Thread k} (h : 8 ≤ wp t) : seatE t < 512 := by
  have := rk_lt t; have := W.wp_lt t; have := ln_lt t; unfold seatE; omega
theorem seatE_inj (W : World k C) {t u : Thread k} (h : 8 ≤ wp t) (h' : 8 ≤ wp u) (hc : ld t.1 = ld u.1) (hs : seatE t = seatE u) : t = u := by
  have := rk_lt t; have := W.wp_lt t; have := ln_lt t
  have := rk_lt u; have := W.wp_lt u; have := ln_lt u
  unfold seatE at hs
  have key : rk t = rk u ∧ wp t = wp u ∧ ln t = ln u := by omega
  refine Prod.ext (block_eq key.1 hc) (Fin.ext ?_)
  have h1 : wp t = wp u := key.2.1; have h2 : ln t = ln u := key.2.2
  change t.2.val / 32 = u.2.val / 32 at h1; change t.2.val % 32 = u.2.val % 32 at h2; omega

theorem back_wp {t : Thread k} {i : Nat} (hx : W.pc t i ∈ backL) (hi : i < (W.runs t).length) (hp : W.Past t i) : 8 ≤ wp t :=
  (acc_role (List.mem_append_right _ (List.mem_map.2 ⟨_, hx, rfl⟩) : (W.pc t i, 144545, epL) ∈ accLp) hi hp rfl).2.2.2.2.1 rfl
theorem last_wp {t : Thread k} {i : Nat} (h : W.pc t i = 2364) (hi : i < (W.runs t).length) (hp : W.Past t i) : wp t = 6 ∧ rk t = 0 :=
  (acc_role (by simp [accLp] : (2364, 129187, mmL) ∈ accLp) hi hp h).2.2.2.2.2.1 rfl
theorem done_wp {t : Thread k} {i : Nat} (h : W.pc t i = 1442) (hi : i < (W.runs t).length) (hp : W.Past t i) : wp t = 4 :=
  (acc_role (by simp [accLp] : (1442, 117153, laL) ∈ accLp) hi hp h).2.2.2.2.2.2 rfl

theorem acc_one {t : Thread k} {i c o : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hpc : W.pc t i = 2364 ∨ W.pc t i = 1442 ∨ W.pc t i ∈ backL) (hv : Valid (env k t) (W.st t i) (W.runs t)[i] (W.st t (i + 1))) : OneAt k (W.runs t)[i] c o := by
  have hr := List.getElem?_eq_getElem hi
  rcases hpc with h | h | h
  · obtain ⟨-, n, u0, u1, -, -, h1⟩ := last_rec h hi hp hr hv
    by_cases ho : o = 229568 + 8 * (n % 2)
    · subst ho; exact one_signal2 h1
    · refine .inr ⟨by rw [h1]; intro st hst e he; rw [List.mem_singleton.1 hst] at he; simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at he; exact ⟨_, he⟩, fun {n1 j1 n2 j2 a a'} g1 _ g3 _ _ _ => ?_⟩
      exfalso
      rw [h1] at g1
      obtain ⟨un, g4, g5⟩ := Option.bind_eq_some_iff.1 g1
      have g4 := List.mem_of_getElem? g4
      have g5 := List.mem_of_getElem? g5
      simp only [List.mem_cons, List.not_mem_nil, or_false] at g4
      rcases g4 with rfl | rfl <;> rw [List.mem_singleton.1 g5] at g3 <;> exact ho (mb_inj g3).2.symm
  · obtain ⟨-, n, u, -, h1⟩ := done_rec h hi hp hr hv; exact .inl ⟨_, h1⟩
  · obtain ⟨-, n, u, -, h1⟩ := back_rec h hi hp hr hv; exact .inl ⟨_, h1⟩

theorem acc_unique {w : SW} {m p : Nat} {a b : W.E} (h : (accP W).arr w m p a) (h' : (accP W).arr w m p b) : a = b := by
  obtain ⟨f, c, s⟩ := w
  have fin : ∀ {t : Thread k} {i o : Nat} {i0 i0' : W.E}, i < (W.runs t).length → W.Past t i → (W.pc t i = 2364 ∨ W.pc t i = 1442 ∨ W.pc t i ∈ backL) → Hit W t i c o (.mb 1 0) a i0 → Hit W t i c o (.mb 1 0) b i0' → a = b := fun hi hp hpc hh hh' => by
    have hr := List.getElem?_eq_getElem hi
    exact hit_same hh hh' hr (acc_one hi hp hpc (hit_valid hh hr))
  cases f with
  | true =>
    obtain ⟨hs, t, i, i0, hp, hi, hn, hk, hh⟩ := acc_full.1 h
    obtain ⟨-, u, j, i0', hp', hi', hn', hk', hh'⟩ := acc_full.1 h'
    rcases hk with ⟨k1, k2, k3⟩ | ⟨k1, k2, k3⟩ <;> rcases hk' with ⟨k1', k2', k3'⟩ | ⟨k1', k2', k3'⟩ <;> [skip; (exfalso; omega); (exfalso; omega); skip]
    · have hw := last_wp k1 hi hp; have hw' := last_wp k1' hi' hp'
      have hm : Mate t u := ⟨block_eq (hw.2.trans hw'.2.symm) (k2.trans k2'.symm), hw.1.trans hw'.1.symm⟩
      have hr := List.getElem?_eq_getElem hi; have hr' := List.getElem?_eq_getElem hi'
      obtain ⟨-, n, _, _, e1, e2, -⟩ := last_rec k1 hi hp hr (hit_valid hh hr)
      obtain ⟨-, n', _, _, e1', e2', -⟩ := last_rec k1' hi' hp' hr' (hit_valid hh' hr')
      obtain ⟨rfl, rfl⟩ := last_one hm hi hi' hp hp' k1 k1' hw (by rw [e2, e2', show t.1 = u.1 from hm.1, show n = n' by omega])
      exact fin hi hp (.inl k1) hh hh'
    · have hw := done_wp k1 hi hp; have hw' := done_wp k1' hi' hp'
      obtain ⟨rfl, rfl⟩ := done_one ⟨Fin.ext (k2.trans k2'.symm), hw.trans hw'.symm⟩ hi hi' hp hp' k1 k1' (hn.trans hn'.symm)
      exact fin hi hp (.inr (.inl k1)) hh hh'
  | false =>
    obtain ⟨hs, t, i, i0, hp, hi, hn, ⟨k1, k2, k3⟩, hh⟩ := acc_empty.1 h
    obtain ⟨-, u, j, i0', hp', hi', hn', ⟨k1', k2', k3'⟩, hh'⟩ := acc_empty.1 h'
    have hw := back_wp k1 hi hp; have hw' := back_wp k1' hi' hp'
    obtain rfl := seatE_inj W hw hw' (k2.trans k2'.symm) (k3.symm.trans k3')
    have hK : (lp t).K = 3436 := (acc_role (List.mem_append_right _ (List.mem_map.2 ⟨_, k1, rfl⟩) : (W.pc t i, 144545, epL) ∈ accLp) hi hp rfl).2.2.1
    unfold rnd at hn hn'; rw [hK] at hn hn'
    obtain rfl := (W.way t).once_eq onceE hi hi' k1 k1' (hn.trans hn'.symm)
    exact fin hi hp (.inr (.inr k1)) hh hh'

theorem acc_seat {w : SW} {m p j r : Nat} {a : W.E} (h : (accP W).arr w m p a) (h' : (accP W).arr w j r a) : m = j ∧ p = r := by
  obtain ⟨f, c, s⟩ := w
  cases f with
  | true =>
    obtain ⟨-, t, i, i0, -, -, hn, hk, hh⟩ := acc_full.1 h
    obtain ⟨-, u, i', i0', -, -, hn', hk', hh'⟩ := acc_full.1 h'
    obtain ⟨rfl, rfl⟩ := hit_whose hh hh'
    refine ⟨by omega, ?_⟩
    rcases hk with ⟨k1, -, k3⟩ | ⟨k1, -, k3⟩ <;> rcases hk' with ⟨k1', -, k3'⟩ | ⟨k1', -, k3'⟩ <;> omega
  | false =>
    obtain ⟨-, t, i, i0, -, -, hn, ⟨-, -, k3⟩, hh⟩ := acc_empty.1 h
    obtain ⟨-, u, i', i0', -, -, hn', ⟨-, -, k3'⟩, hh'⟩ := acc_empty.1 h'
    obtain ⟨rfl, rfl⟩ := hit_whose hh hh'
    exact ⟨by omega, k3.trans k3'.symm⟩

theorem acc_arrives {w : SW} {m p : Nat} {a : W.E} (h : (accP W).arr w m p a) : p < ((accP W).mode w m).slots ∧ Update W.H a (((accP W).mode w m).upd p) ∧ W.H.obj a = true ∧ W.H.fp a = mb k w.c w.offA := by
  have hp : p < if w.fill then 2 else 512 := by
    obtain ⟨f, c, s⟩ := w
    cases f with
    | true => obtain ⟨-, t, i, i0, -, -, -, hk, -⟩ := acc_full.1 h; simp only [ite_true]; omega
    | false => obtain ⟨-, t, i, i0, hpa, hi, -, ⟨k1, -, rfl⟩, -⟩ := acc_empty.1 h; exact seatE_lt W (back_wp k1 hi hpa)
  obtain ⟨-, t, i, i0, -, -, -, -, -, hh⟩ := acc_hits h
  have hu : ((accP W).mode w m).upd p = .mb 1 0 := by simp [accP, Mode.upd, hp]
  refine ⟨by simpa [accP, Mode.slots] using hp, ?_⟩
  rw [hu]; exact hit_update hh

/-- An update comes after its thread's waits. -/
theorem acc_held {q a i0 : W.E} {t : Thread k} {i jq jw c o : Nat} {l : List Loc} {sm : Strength Rd} {cd : Cond} {v : Val} (hq : W.H.ev q = .own t (t, jq) jw (.acc ⟨l, .read sm (.wait cd) v⟩)) (h : Hit W t i c o (.mb 1 0) a i0) (hlt : jq < i) (hi : i < (W.runs t).length) (hp : W.Past t i) (hpc : W.pc t i = 2364 ∨ W.pc t i = 1442 ∨ W.pc t i ∈ backL) : W.H.Before q a := by
  have hr := List.getElem?_eq_getElem hi
  exact hit_held hq h hlt (hit_shape h hr (acc_one hi hp hpc (hit_valid h hr)))

/-- **An accumulator that is empty again was full before**, for each block's epilogue. -/
theorem empty_to_full (TN : Sums W) {e q : W.E} (E : (accP W).Earlier W.H e) {c s m : Nat} (hc : c < 148) (hq : (accP W).wait ⟨false, ld c, s⟩ (m + 1) q) (hb : W.H.Before q e) : ∃ q', (accP W).wait ⟨true, c, s⟩ (m + 1) q' ∧ W.H.Before q' e := by
  obtain ⟨u, h1, h2, h3⟩ := thread W c 8 0 hc (by decide) (by decide)
  obtain ⟨a, h4, h5, -⟩ := E _ _ _ hq hb m (Nat.lt_succ_self m) (seatE u) (by have := seatE_lt W (t := u) (by omega); simpa [accP, Mode.slots] using this)
  obtain ⟨hs, t, i, i0, hp, hi, hn, ⟨k1, k2, k3⟩, hh⟩ := acc_empty.1 h4
  obtain rfl := seatE_inj W (by omega) (back_wp k1 hi hp) (by rw [k2, h1]) k3
  obtain ⟨j, y, hroot⟩ := hh.root
  obtain ⟨jq, q', v, g1, -, -, g2, g3⟩ := epi_there TN hroot (n := 2 * m + s) (by rw [(epi_cnt hi hp).1 k1]; omega)
  rw [h1, show (2 * m + s) % 2 = s by omega, show (2 * m + s) / 2 = m by omega] at g3
  exact ⟨q', g3, (acc_held g2 hh g1 hi hp (.inr (.inr k1))).trans (h5.trans hb)⟩

theorem acc_reuse (TN : Sums W) {w : SW} {m p : Nat} {a : W.E} (h : (accP W).arr w (m + 1) p a) (E : (accP W).Earlier W.H a) : ∃ q, (accP W).wait w (m + 1) q ∧ W.H.Before q a := by
  obtain ⟨f, c, s⟩ := w
  cases f with
  | true =>
    obtain ⟨hs, t, i, i0, hp, hi, hn, hk, hh⟩ := acc_full.1 h
    obtain ⟨j, y, hroot⟩ := hh.root
    have ht := W.set.cta t
    rcases hk with ⟨k1, k2, -⟩ | ⟨k1, k2, -⟩
    · have hw := last_wp k1 hi hp
      obtain ⟨jq, q, v, g1, -, -, g2, g3⟩ := mm_there TN hroot (n := 2 * (m + 1) + s) (by rw [(mm_cnt hi hw).1 (by omega)]; omega)
      rw [show t.1.val = ld c by have := hw.2; unfold rk ld at *; omega, show (2 * (m + 1) + s) % 2 = s by omega, show (2 * (m + 1) + s) / 2 = m + 1 by omega] at g3
      exact empty_to_full TN E (by unfold ld at *; omega) g3 (acc_held g2 hh g1 hi hp (.inl k1))
    · -- the loader's last step of the round comes after the matrix unit's work in the round, six steps before
      have hw := done_wp k1 hi hp
      have h9 : stp W t i = begins W t.1 (rnd W t i) := stands (s := .over) ⟨by omega, by omega⟩ hi.le hp (by rw [k1]; decide) (by rw [hw, k1]; rfl)
      generalize hr : 2 * (m + 1) + s = r at *
      have hr1 : rnd W t i = r + 1 := by omega
      rw [hr1] at h9
      have hb : begins W t.1 (r + 1) = begins W t.1 r + lenAt W t.1 r := rfl
      have hlen := len_two W t.1 r
      have h7 : Told7 W t.1 r := told7 ⟨by omega, by omega⟩ hi.le hp (by rw [k1]; decide) (by rw [hw, k1]; rfl) hr1
      obtain ⟨jq, q, o, sc, v, g1, -, -, -, g2, g3⟩ := stage_there TN ⟨by omega, by omega⟩ hroot (n := begins W t.1 (r + 1) - 1) (by omega)
      have hqa := acc_held g2 hh g1 hi hp (.inr (.inl k1))
      obtain ⟨G, hG⟩ : ∃ G, begins W t.1 (r + 1) = G + 1 := ⟨begins W t.1 (r + 1) - 1, by omega⟩
      rw [show begins W t.1 (r + 1) - 1 = G by omega] at g3
      have hl : lapW (wp t) G = G / 6 := by unfold lapW; rw [ite_eq_right (by omega)]
      rw [decide_eq_false (show wp t ≠ 6 by omega), hl] at g3
      obtain ⟨a1, f1, f2, -⟩ := (((stage_ruled TN).good W.ha q).wait g3).reached (G / 6 - 1) (by omega) 0 (by simp only [stageP, Bool.false_eq_true, ite_false, Mode.slots]; split <;> simp)
      obtain ⟨-, u, iu, j1, i1, hpu, hiu, hx, hg, ⟨hc, rfl⟩, hhu⟩ := arr_empty.1 f1
      rw [ite_eq_left rfl] at hc
      obtain ⟨-, -, hwu, -, hku⟩ := empty_role hx hiu hpu rfl
      have hku : W.pc u iu = 2255 ∨ W.pc u iu = 2352 := by rcases hku with h | h <;> [exact h.2; cases h.1]
      obtain ⟨-, -, nu, gu, b1, b2, b3⟩ := act_round (List.mem_append_left _ (List.mem_append_right _ hx)) hiu hpu rfl
      have h7u : Told7 W u.1 nu := told7 ⟨by omega, by omega⟩ hiu.le hpu (by rcases hku with h | h <;> rw [h] <;> decide) (by rw [hwu, hc.1]; rcases hku with h | h <;> rw [h] <;> rfl) b1
      have hgu : gu = G - 6 := by omega
      have hrn : rnd W u iu = r + 1 := by
        have h1 := (turn_pair TN (g := gu) (c := t.1) (c' := u.1) hc.2.symm h7 h7u (by omega) (by rw [← b3]; exact (round_in (len_pos W u.1) gu).2)).1
        have h2 : turnOf W t.1 gu = r := round_is (len_pos W t.1) (by change begins W t.1 r ≤ gu; omega) (by change gu < begins W t.1 (r + 1); omega)
        omega
      obtain ⟨ju, yu, hrootu⟩ := hhu.root
      obtain ⟨jr, q1, v1, e1, -, -, e2, e3⟩ := mm_there TN hrootu (n := r) (by rw [(mm_cnt hiu ⟨hwu, hc.1⟩).1 (by omega)]; omega)
      have hr' := List.getElem?_eq_getElem hiu
      have one := one_empty hx hiu hpu hr' (hit_valid hhu hr') (c := t.1.val) hg
      rw [show (6 * (G / 6 - 1) + G % 6) % 6 = G % 6 by omega] at one
      have hb1 := hit_held e2 hhu e1 (hit_shape hhu hr' one)
      rw [show u.1.val = ld c by have := hc.1; have := hc.2; unfold rk ld at *; omega, show r % 2 = s by omega, show r / 2 = m + 1 by omega] at e3
      exact empty_to_full TN E (by omega) e3 (hb1.trans (f2.trans hqa))
  | false =>
    obtain ⟨hs, t, i, i0, hp, hi, hn, ⟨k1, k2, -⟩, hh⟩ := acc_empty.1 h
    obtain ⟨j, y, hroot⟩ := hh.root
    obtain ⟨jq, q, v, g1, -, -, g2, g3⟩ := epi_there TN hroot (n := 2 * (m + 1) + s) (by rw [(epi_cnt hi hp).1 k1]; omega)
    have hqa := acc_held g2 hh g1 hi hp (.inr (.inr k1))
    obtain ⟨a1, f1, f2, -⟩ := E _ _ _ g3 hqa (m + 1) (by omega) 0 (by simp [accP, Mode.slots])
    obtain ⟨-, u, iu, i1, hpu, hiu, hnu, hku, hhu⟩ := acc_full.1 f1
    obtain ⟨k1', k2', -⟩ := hku.resolve_right fun h => by omega
    have hw := last_wp k1' hiu hpu
    obtain ⟨ju, yu, hrootu⟩ := hhu.root
    obtain ⟨jr, q1, v1, e1, -, -, e2, e3⟩ := mm_there TN hrootu (n := 2 * (m + 1) + s) (by rw [(mm_cnt hiu hw).1 (by omega)]; omega)
    rw [show u.1.val = c by have := hw.2; unfold rk ld at *; omega, show (2 * (m + 1) + s) % 2 = s by omega, show (2 * (m + 1) + s) / 2 = m + 1 by omega] at e3
    exact ⟨q1, e3, (acc_held e2 hhu e1 hiu hpu (.inl k1')).trans (f2.trans hqa)⟩

theorem acc_floor (TN : Sums W) {w : SW} {j : Nat} {q : W.E} (h : (accP W).wait w (j + 2) q) : ∃ r, (accP W).wait w (j + 1) r ∧ W.H.po r q := by
  obtain ⟨f, c, s⟩ := w
  cases f with
  | true =>
    obtain ⟨hs, t, i, n, o, sc, v, hi, hc, hn, ⟨h1, h2, h3⟩, hq⟩ := acc_wfull.1 h
    have := (epi_cnt hi (past_of hq)).2 h1
    obtain ⟨jq, r, v', g1, -, -, g2, g3⟩ := epi_there TN hq (n := n - 2) (by omega)
    rw [hc, show (n - 2) % 2 = s by omega, show (n - 2) / 2 + 1 = j + 1 by omega] at g3
    exact ⟨r, g3, po g2 hq (.inl g1)⟩
  | false =>
    obtain ⟨hs, t, i, n, o, sc, v, hi, hc, hn, ⟨h1, h3⟩, hq⟩ := acc_wempty.1 h
    have hw : wp t = 6 ∧ rk t = 0 := by
      rcases h1 with h1 | h1
      · exact (acc_role (by simp [accLp] : (2138, 129187, mmL) ∈ accLp) hi (past_of hq) h1.1).2.2.2.2.2.1 rfl
      · exact (acc_role (by simp [accLp] : (2389, 129187, mmL) ∈ accLp) hi (past_of hq) h1.1).2.2.2.2.2.1 rfl
    have := (mm_cnt hi hw).2 (by omega)
    obtain ⟨jq, r, v', g1, -, -, g2, g3⟩ := mm_there TN hq (n := n - 2) (by omega)
    rw [hc, show (n - 2) % 2 = s by omega, show (n - 2) / 2 = j + 1 by omega] at g3
    exact ⟨r, g3, po g2 hq (.inl g1)⟩

theorem acc_waits {w : SW} {q : W.E} (h : (accP W).Wait w q) : W.H.fp q = mb k w.c w.offA := by
  obtain ⟨m, -, t, i, n, o, sc, v, -, -, -, -, hq⟩ := h
  exact fp_own_lone hq mb_lone

theorem acc_word {w : SW} (h : (accP W).Active w) : ∃ z, (accP W).Word W.H w z := by
  have go : w.s < 2 ∧ ∃ (e : W.E) (t : Thread k) (i j : Nat) (y : Ev Loc), W.H.ev e = .own t (t, i) j y ∧ (279 ≤ W.pc t i ∧ W.pc t i < 6503) ∧ ld w.c = ld t.1 := by
    obtain ⟨e, ⟨m, p, h⟩ | ⟨m, h⟩⟩ := h
    · obtain ⟨hs, t, i, i0, -, -, -, hpc, hld, hh⟩ := acc_hits h
      obtain ⟨j, y, hroot⟩ := hh.root
      exact ⟨hs, i0, t, i, j, y, hroot, by rcases hpc with h | h | h <;> [omega; omega; exact (by decide : ∀ p ∈ backL, 279 ≤ p ∧ p < 6503) _ h], hld.symm⟩
    · obtain ⟨hs, t, i, n, o, sc, v, -, hc, -, hk, hq⟩ := h
      exact ⟨hs, e, t, i, _, _, hq, by split at hk <;> omega, by rw [hc]⟩
  obtain ⟨hs, e, t, i, j, y, he, h242, hc⟩ := go
  obtain ⟨p, hx⟩ : ∃ p, (p, w.offA, (if w.fill then 2 else 512), (if w.fill then 2 else 512)) ∈ inits := by
    obtain ⟨f, c, s⟩ := w
    simp only at hs
    have key : ∀ f, ∀ s < 2, ∃ y ∈ inits, y.2 = (SW.offA ⟨f, 0, s⟩, (if f then 2 else 512), (if f then 2 else 512)) := by decide
    obtain ⟨⟨p, r⟩, h1, h2⟩ := key f s hs
    exact ⟨p, by simp only at h2; subst h2; exact h1⟩
  refine plan_word hx he h242 hc (fun h1 h2 h3 h4 => acc_hit hs h1 h2 h3 h4) (fun h1 h2 h3 h4 h5 => acc_reader hs h1 h2 h3 h4 h5) ?_ (fun ⟨m, p, h⟩ => (acc_arrives h).2.2) (fun h => acc_waits h)
  rw [ite_self]
  simp [accP, Mode.state, Mode.came, Mode.debt, Mode.brought, Mode.told, MbState.fresh]

/-- **The plan of the accumulators is kept.** -/
theorem acc_ruled (TN : Sums W) : (accP W).Rules W.H where
  finite := W.he.finite_noninitial
  valid w m := by simp only [accP]; split <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> simp
  next w m := by simp [accP, Mode.state, Mode.came, Mode.debt, Mode.brought, Mode.told]
  word w h := acc_word h
  bounds h := (acc_arrives h).1
  unique h h' := acc_unique h h'
  seat h h' := acc_seat h h'
  update h := (acc_arrives h).2.1
  test := by
    rintro w m q ⟨-, t, i, n, o, sc, v, -, -, -, -, hq⟩
    exact .inl ⟨rfl, _, _, _, _, _, _, _, hq⟩
  reuse h E := acc_reuse TN h E
  floor h _ := acc_floor TN h
end World
end Lachesis.MegaMoeEightGpus
