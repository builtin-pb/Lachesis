import Kernels.MegaMoeEightGpus.LackE
import Kernels.MegaMoeEightGpus.HaltP
import Kernels.MegaMoeEightGpus.StageZ
import Kernels.MegaMoeEightGpus.StageI

/-! # Who halts at a word of a ring

The word's lap: who halts there lacks an arrival of the lap before the one that it would not wait for, or that lap too is full. -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World Exec.Ring2

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C} {t u : Thread k} {i j : Nat} {a : Access Loc Empty .thread}

namespace World
/-- What a halt in a record of a test and a wait is at. -/
theorem Halts.second (h : W.Halts t i j a) {rc : Rec} (hr : (W.runs t)[i]? = some rc) {l l' : List Loc} {s s' : Strength Rd} {c c' : Cond} {v v' : Val}
    (hrc : rc = ⟨[[.acc ⟨l, .read s (.test c) v⟩], [.acc ⟨l', .read s' (.wait c') v'⟩]], []⟩) : a = ⟨l', .read s' (.wait c') v'⟩ ∧ ∃ e y, W.H.ev e = .own t (t, i) 0 y := by
  obtain ⟨n, hn⟩ := h.at_
  have h1 := (own_of hr).1 hn
  have hb := h.blocks
  subst hrc
  match j, n, h1 with
  | 0, 0, h1 => simp at h1; subst h1; cases hb
  | 0, n + 1, h1 => simp at h1
  | 1, 0, h1 =>
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.bind_some, Option.some.injEq, Ev.acc.injEq] at h1
    obtain ⟨e, he⟩ := h.before (j' := 0) (m := 0) (z := .acc ⟨l, .read s (.test c) v⟩) (by decide) ((own_of hr).2 rfl)
    exact ⟨h1.symm, e, _, he⟩
  | 1, n + 1, h1 => simp at h1
  | j + 2, _, h1 => simp at h1

/-- **Nobody halts for phase 0 of a word** that has been set up and that nothing has updated. -/
theorem Halts.fresh (S : W.Stopped) {p c off n0 n1 : Nat} (hx : (p, off, n0, n1) ∈ inits) {sm' : Strength Rd} {v : Val} (h : W.Halts t i j ⟨mb k c off, .read sm' (.wait (.parity (0 % 2 == 0))) v⟩) {e : W.E} {j0 : Nat} {y : Ev Loc} (he : W.H.ev e = .own t (t, i) j0 y) (h242 : 279 ≤ W.pc t i ∧ W.pc t i < 6503) (hc : ld c = ld t.1)
    (H : ∀ {a : W.E} {o : Nat}, W.H.In a (sm k c o) → off ≤ o ∧ o < off + 8 → ¬W.H.IsInit a → W.H.Writes a → Sets W c off a) : False := by
  obtain ⟨u, iz, z, n, hu, -, hpz, hiz, hpaz, hz, -⟩ := inited he h242 hc hx
  have h0 : sm k c off ∈ mb k c off := mem_mb.2 ⟨rfl, le_rfl, by omega⟩
  have wz : W.H.Writes z := by simp [Exec.Writes, Exec.acc?, hz, Op.writes]
  have key : ∀ w' l', l' ∈ mb k c off → W.LastW w' l' → w' = z := fun w' l' h1 h2 => by
    have inz : W.H.In z l' := by rw [Exec.In, fp_own_lone hz mb_lone]; exact h1
    have hni : ¬W.H.IsInit w' := fun hi => by
      refine h2.2.2 z wz inz (W.ha.wf.co_init _ _ hi wz ⟨l', h2.2.1, inz⟩ ?_)
      rintro rfl; obtain ⟨_, _, h⟩ := hi; rw [hz] at h; cases h
    obtain ⟨j', h3, rfl⟩ := List.mem_map.1 h1
    rw [List.mem_range] at h3
    obtain ⟨p', m0, m1, u', iz', n', g1, g2, g3, g4, g5, g6⟩ := H (o := off + j') h2.2.1 ⟨by omega, by omega⟩ hni h2.1
    have : p' = p := (by decide +kernel : ∀ x ∈ inits, ∀ x' ∈ inits, x.2.1 = x'.2.1 → x.1 = x'.1) _ g1 _ hx rfl
    subst this
    obtain ⟨rfl, rfl⟩ := init_once hx (Fin.ext (hu.trans g2.symm)) hiz hpaz hpz g4 g5 g3
    obtain ⟨-, n2, -, h6⟩ := init_at hx hiz hpaz hpz
    exact own_one (List.getElem?_eq_getElem hiz) (by rw [h6]; rfl) g6 hz
  have h1 := h.obj S (v0 := W.H.wv z) (by simp [Exec.wv, hz, Exec.acc?, Val.obj]) (by rw [map_lone mb_lone]; exact h0) fun w' l' h2 h3 => by rw [key w' l' (by rwa [map_lone mb_lone] at h2) h3]
  simp [Exec.wv, hz, Exec.acc?, Op.withVal, Op.answers, Cond.eval, MbState.fresh] at h1

variable {I : Type} {T : Plan I W.E} {w : I} {z : W.E} {m : Nat}

/-- **Who halts at a ring's word** lacks an arrival of the lap before the one that it would not wait for, or that lap too is full: as `Halts.parity`. -/
theorem Halts.lap (S : W.Stopped) (H : T.Rules W.H) (hw : T.Word W.H w z) (hn : (T.mode w 0).named = false) {fp : List Loc} {sm : Strength Rd} {v : Val} (h : W.Halts t i j ⟨fp, .read sm (.wait (.parity (m % 2 == 0))) v⟩) (hf : ∀ l, l ∈ fp.map k.byte ↔ W.H.In z l) :
    (∃ m', m = m' + 1 ∧ ¬T.Filled w m') ∨ T.Filled w m := by
  by_contra hcon
  push Not at hcon
  obtain ⟨done, missing⟩ := hcon
  obtain ⟨s, n, S', hl⟩ := hw.last H W.ha
  obtain ⟨l, hz⟩ := hw.byte
  have hle := Nat.le_of_not_lt (mt (hl.complete_iff H hw m).mpr missing)
  have hge : m ≤ n := by
    cases m with
    | zero => omega
    | succ j => exact (hl.complete_iff H hw j).mp (done j rfl)
  have he : n = m := by omega
  have h1 := h.obj S (v0 := (T.mode w n).state n S') (Mode.state_obj _ _ _) ((hf l).2 hz) fun w' l' h2 h3 => by
    have h4 : w' = s := by
      rcases hl.maximal w' h3.1 ⟨l', h3.2.1, (hf l').1 h2⟩ with h1 | h1
      · exact h1
      · exact absurd h1 (h3.2.2 s hl.writes ((hl.same l').2 ((hf l').1 h2)))
    rw [h4]; exact hl.value
  subst he
  have hn := (H.named w n).trans hn
  cases hm : T.mode w n <;> simp only [hm, Mode.named, Bool.false_eq_true, Bool.true_eq_false, reduceCtorEq] at hn
  rw [hm] at h1
  simp only [Op.withVal, Op.answers, Mode.state, Cond.eval] at h1
  rcases Nat.mod_two_eq_zero_or_one n with h2 | h2 <;> simp [h2] at h1 <;> omega

/-- As `Halts.lap`, for a word that somebody has set up. -/
theorem Halts.ring (S : W.Stopped) (H : T.Rules W.H) (hn : (T.mode w 0).named = false) {p c off n0 n1 : Nat} (hx : (p, off, n0, n1) ∈ inits) {sm' : Strength Rd} {v : Val} (h : W.Halts t i j ⟨mb k c off, .read sm' (.wait (.parity (m % 2 == 0))) v⟩) {e : W.E} {j0 : Nat} {y : Ev Loc} (he : W.H.ev e = .own t (t, i) j0 y) (h242 : 279 ≤ W.pc t i ∧ W.pc t i < 6503) (hc : ld c = ld t.1)
    (hit : ∀ {a : W.E} {o : Nat}, W.H.In a (sm k c o) → off ≤ o ∧ o < off + 8 → ¬W.H.IsInit a → W.H.Writes a → Sets W c off a ∨ ∃ m p, T.arr w m p a) (hf : ∀ {a : W.E}, T.Arr w a → W.H.fp a = mb k c off) :
    (∃ m', m = m' + 1 ∧ ¬T.Filled w m') ∨ T.Filled w m := by
  by_cases ha : ∃ a, T.Arr w a
  · obtain ⟨a, ha⟩ := ha
    obtain ⟨z, hz⟩ := H.word w ⟨a, .inl ha⟩
    exact h.lap S H hz hn fun l => by rw [map_lone mb_lone, ← hz.arr a ha l, Exec.In, hf ha]
  · left
    cases m with
    | zero => exact (h.fresh S hx he h242 hc fun h1 h2 h3 h4 => (hit h1 h2 h3 h4).resolve_right fun ⟨m, p, h5⟩ => ha ⟨_, m, p, h5⟩).elim
    | succ m =>
      refine ⟨m, rfl, fun hF => ?_⟩
      obtain ⟨a, h1⟩ := hF 0 (Mode.valid_slots (H.valid w m))
      exact ha ⟨a, _, _, h1⟩

/-- The first and the later laps of a stage's word, for who halts there. -/
theorem halt_stage (S : W.Stopped) (TN : Sums W) (h : W.Halts t i j a) (hno : ¬W.AtMeet t i a) (hw : 4 ≤ wp t ∧ wp t ≤ 6) (hpc : W.pc t i ∈ stLs (wp t) (rk t)) :
    (∃ m', lapW (wp t) (stp W t i) = m' + 1 ∧ ¬(stageP W).Filled ⟨decide (wp t = 6), t.1, stp W t i % 6⟩ m') ∨ (stageP W).Filled ⟨decide (wp t = 6), t.1, stp W t i % 6⟩ (lapW (wp t) (stp W t i)) := by
  obtain ⟨-, -, rc, hr, hv, -⟩ := h.wait hno
  obtain ⟨o, sc, h4, h5⟩ := waits_in hw (rk_lt t) _ hpc
  obtain ⟨-, u0, u1, h6⟩ := stage_wait h4 h.lt h.past rfl hr hv
  obtain ⟨rfl, e, y, he⟩ := h.second hr h6
  have e1 : (stp W t i / 6 + if decide (wp t = 6) = true then 1 else 0) = lapW (wp t) (stp W t i) := by unfold lapW; split <;> simp_all
  rw [e1] at h
  have h242 : 279 ≤ W.pc t i ∧ W.pc t i < 6503 := of_loops (P := fun w r => ∀ p ∈ stLs w r, 279 ≤ p ∧ p < 6503) (by decide) hw (rk_lt t) _ hpc
  have hs : stp W t i % 6 < 6 := Nat.mod_lt _ (by decide)
  obtain ⟨p, hx⟩ : ∃ p, (p, (SW.off ⟨decide (wp t = 6), t.1, stp W t i % 6⟩), (if decide (wp t = 6) then 3 else 1), 2) ∈ inits := by
    have key : ∀ f, ∀ s < 6, ∃ y ∈ inits, y.2 = (SW.off ⟨f, 0, s⟩, (if f then 3 else 1), 2) := by decide
    obtain ⟨⟨p, r⟩, h1, h2⟩ := key (decide (wp t = 6)) _ hs
    exact ⟨p, by simp only at h2; subst h2; exact h1⟩
  refine h.ring S (stage_ruled TN) ?_ hx he h242 rfl (fun h1 h2 h3 h4 => stage_hit TN (w := ⟨_, _, _⟩) hs h1 h2 h3 h4) fun ⟨_, _, h⟩ => (stage_arrives h).2.2.2
  simp only [stageP]; split <;> rfl
theorem acc_inits (f : Bool) (c n : Nat) : ∃ p, (p, SW.offA ⟨f, c, n % 2⟩, (if f then 2 else 512), (if f then 2 else 512)) ∈ inits := by
  have key : ∀ f, ∀ s < 2, ∃ y ∈ inits, y.2 = (SW.offA ⟨f, 0, s⟩, (if f then 2 else 512), (if f then 2 else 512)) := by decide
  obtain ⟨⟨p, r⟩, h1, h2⟩ := key f (n % 2) (Nat.mod_lt _ (by decide))
  exact ⟨p, by simp only at h2; subst h2; exact h1⟩

/-- Who halts at an accumulator's word lacks an arrival of the lap before, or the lap itself is full. -/
theorem halt_acc (S : W.Stopped) (TN : Sums W) {t : Thread k} {i j : Nat} {a : Access Loc Empty .thread} (h : W.Halts t i j a) (hno : ¬W.AtMeet t i a) :
    (∀ n, W.pc t i = 3458 → rnd W t i = n + 1 → ¬(accP W).Filled ⟨true, t.1, n % 2⟩ (n / 2) ∨ (accP W).Filled ⟨true, t.1, n % 2⟩ (n / 2 + 1)) ∧
    (∀ n, (W.pc t i = 2138 ∧ rnd W t i = n + 1 ∨ W.pc t i = 2389 ∧ rnd W t i = n) → (2 ≤ n ∧ ¬(accP W).Filled ⟨false, t.1, n % 2⟩ (n / 2 - 1)) ∨ (accP W).Filled ⟨false, t.1, n % 2⟩ (n / 2)) := by
  obtain ⟨-, -, rc, hr, hv, -⟩ := h.wait hno
  obtain ⟨w1, w2⟩ := acc_wait h.lt h.past hr hv
  have go : ∀ (f : Bool) (n m : Nat) (sm : Strength Rd) (v : Val) (e : W.E) (y : Ev Loc), 279 ≤ W.pc t i ∧ W.pc t i < 6503 → W.H.ev e = .own t (t, i) 0 y → a = ⟨mb k t.1 (SW.offA ⟨f, t.1, n % 2⟩), .read sm (.wait (.parity (m % 2 == 0))) v⟩ →
      (∃ m', m = m' + 1 ∧ ¬(accP W).Filled ⟨f, t.1, n % 2⟩ m') ∨ (accP W).Filled ⟨f, t.1, n % 2⟩ m := fun f n m sm v e y h1 h2 h3 => by
    subst h3
    obtain ⟨p, hx⟩ := acc_inits f t.1 n
    exact h.ring S (acc_ruled TN) (by simp only [accP]; rfl) hx h2 h1 rfl (fun g1 g2 g3 g4 => acc_hit (w := ⟨f, _, _⟩) (Nat.mod_lt _ (by decide)) g1 g2 g3 g4) fun ⟨_, _, h⟩ => (acc_arrives h).2.2.2
  refine ⟨fun n h1 h2 => ?_, fun n h1 => ?_⟩
  · obtain ⟨n', u0, u1, h3, h4⟩ := w1 h1
    obtain rfl : n' = n := by omega
    obtain ⟨ha, e, y, he⟩ := h.second hr h4
    rcases go true n' (n' / 2 + 1) _ _ e y (by omega) he ha with ⟨m, h5, h6⟩ | h5
    · obtain rfl : m = n' / 2 := by omega
      exact .inl h6
    · exact .inr h5
  · obtain ⟨n', u0, u1, h3, h4⟩ := w2 (by omega)
    obtain rfl : n' = n := by omega
    obtain ⟨ha, e, y, he⟩ := h.second hr h4
    rcases go false n' (n' / 2) _ _ e y (by omega) he ha with ⟨m, h5, h6⟩ | h5
    · exact .inl ⟨by omega, by rw [show n' / 2 - 1 = m by omega]; exact h6⟩
    · exact .inr h5

end World
end Lachesis.MegaMoeEightGpus
