import Kernels.MegaMoe.LackR6

/-! # Who halts at a ring of the matrix work

The word's lap, and why the lap beyond the one waited for is not full: its arrivals lie behind waits that have heard an act of the halting thread's own warp in the very step that it halts before. -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World Exec.Ring2

set_option maxRecDepth 100000

/-- Where a stage's word is updated, all elections waited for are over. -/
theorem acts_el : ((fullL ++ emptyL).all fun (p, _) => [(4, 0), (4, 1), (5, 0), (5, 1), (6, 0), (6, 1)].all fun (w, r) => !(roleAt p).testBit (2 * w + r) || decide (tab (elT w r) p = some 0)) = true := by decide +kernel
theorem els_in : ([(4, 0), (4, 1), (5, 0), (5, 1), (6, 0), (6, 1)].all fun (w, r) => (elLs w r).all fun K => electL.any fun y => Nat.beq y.2 K) = true := by decide +kernel

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C} {t u : Thread k} {i j : Nat} {a : Access Loc Empty .thread}

namespace World
/-- **No mate has been elected for more steps than a halting lane has waited for.** -/
theorem Halts.ahead (h : W.Halts t i j a) (hm : Mate u t) {iu p K : Nat} (hx : (p, K) ∈ electL) (hi : iu < (W.runs u).length) (hp : W.Past u (iu + 1)) (hpc : W.pc u iu = K) (hw : 4 ≤ wp t ∧ wp t ≤ 6) : stp W u iu ≤ stp W t i := by
  have hk : (line K).2.mask.isSome ∧ 24 ≤ K := by
    have := List.all_eq_true.1 elects_ok _ hx
    simp only [Bool.and_eq_true, ble_dec, decide_eq_true_eq] at this; exact ⟨this.2, this.1.1.1.2⟩
  obtain ⟨i0, _, _, _, _, _, _, _, _, _, b1, b2, b3, -, -, b4, hT⟩ := mate_there hm hi hp (by rw [hpc]; exact hk.1)
  have h1 := (elect_step hx hi (hp.mono (Nat.le_succ iu)) hpc).2
  have h2 := (elect_step hx b1 b2 (b4.trans hpc)).2
  have hr : rk u = rk t := by unfold rk; rw [hm.1]
  have h3 := (cntL_mate (by rw [hm.2]; exact hw) hT).1
  rw [hm.2, hr] at h1 h3
  have h4 : i0 ≤ i := by rcases h.last b3 with h | h <;> omega
  have h5 : stp W t i0 ≤ stp W t i := cntL_mono h4
  omega
/-- Nor for a step whose work one has done. -/
theorem Halts.ahead' (h : W.Halts t i j a) (hm : Mate u t) {iu p q : Nat} (hx : (p, q) ∈ fullL ++ emptyL) (hi : iu < (W.runs u).length) (hp : W.Past u iu) (hpc : W.pc u iu = p) (h24 : 24 ≤ p) (hw : 4 ≤ wp t ∧ wp t ≤ 6) : stp W u iu ≤ stp W t i := by
  have hwu : 4 ≤ wp u ∧ wp u ≤ 6 := by rw [hm.2]; exact hw
  have h1 : ([(wp u, rk u)].all fun (w, r) => !(roleAt p).testBit (2 * w + r) || decide (tab (elT w r) p = some 0)) = true := of_loops (P := fun w r => ([(w, r)].all fun (w, r) => !(roleAt p).testBit (2 * w + r) || decide (tab (elT w r) p = some 0)) = true) (by have := List.all_eq_true.1 acts_el _ hx; simpa using this) hwu (rk_lt u)
  have h2 := role hi hp (by rw [hpc]; exact h24)
  rw [hpc] at h2
  simp only [List.all_cons, List.all_nil, Bool.and_true, h2, Bool.not_true, Bool.false_or, decide_eq_true_eq] at h1
  have h3 := el_at (W := W) hwu hi (a := 0) (by rw [hpc]; exact h1)
  cases hg : stp W u iu with
  | zero => omega
  | succ g =>
    obtain ⟨j', j1, j2, j3⟩ := cntL_nth (L := elLs (wp u) (rk u)) (st := W.st u) (n := g) (i := iu) (by omega)
    have h4 : ((elLs (wp u) (rk u)).all fun K => electL.any fun y => Nat.beq y.2 K) = true := of_loops (P := fun w r => ((elLs w r).all fun K => electL.any fun y => Nat.beq y.2 K) = true) (by simpa using els_in) hwu (rk_lt u)
    obtain ⟨⟨p', K⟩, h5, h6⟩ := List.any_eq_true.1 (List.all_eq_true.1 h4 _ j2)
    rw [Nat.beq_eq] at h6
    have h7 := h.ahead hm h5 (iu := j') (by omega) (hp.mono j1) h6.symm hw
    have h8 := (elect_step h5 (i := j') (by omega) (hp.mono j1.le) h6.symm).2
    omega

variable {I : Type} {T : Plan I W.E} {w : I} {z : W.E} {m : Nat}

/-- **Who halts at a ring's word** lacks an arrival of the lap before the one that it would not wait for, or that lap too is full: as `Halts.parity`. -/
theorem Halts.lap (S : W.Stopped) (H : T.Rules W.H) (hw : T.Word W.H w z) (hn : (T.mode w 0).named = false) {fp : List Loc} {sm : Strength Rd} {v : Val} (h : W.Halts t i j ⟨fp, .read sm (.wait (.parity (m % 2 == 0))) v⟩) (hf : ∀ l, l ∈ fp ↔ W.H.In z l) :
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
theorem Halts.fresh (S : W.Stopped) {p c off n0 n1 : Nat} (hx : (p, off, n0, n1) ∈ inits) {sm' : Strength Rd} {v : Val} (h : W.Halts t i j ⟨mb c off, .read sm' (.wait (.parity (0 % 2 == 0))) v⟩) {e : W.E} {j0 : Nat} {y : Ev Loc} (he : W.H.ev e = .own t (t, i) j0 y) (h242 : 242 ≤ W.pc t i) (hc : ld c = ld t.1)
    (H : ∀ {a : W.E} {o : Nat}, W.H.In a (sm c o) → off ≤ o ∧ o < off + 8 → ¬W.H.IsInit a → W.H.Writes a → Sets W c off a) : False := by
  obtain ⟨u, iz, z, n, hu, -, hpz, hiz, hpaz, hz, -⟩ := inited he h242 hc hx
  have h0 : sm c off ∈ mb c off := mem_mb.2 ⟨rfl, le_rfl, by omega⟩
  have wz : W.H.Writes z := by simp [Exec.Writes, Exec.acc?, hz, Op.writes]
  have key : ∀ w' l', l' ∈ mb c off → W.LastW w' l' → w' = z := fun w' l' h1 h2 => by
    have inz : W.H.In z l' := by unfold Exec.In Exec.fp; rw [hz]; exact h1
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
  have h1 := h.obj S (v0 := W.H.wv z) (by simp [Exec.wv, hz, Exec.acc?, Val.obj]) h0 fun w' l' h2 h3 => by rw [key w' l' h2 h3]
  simp [Exec.wv, hz, Exec.acc?, Op.withVal, Op.answers, Cond.eval, MbState.fresh] at h1

/-- As `Halts.lap`, for a word that somebody has set up. -/
theorem Halts.ring (S : W.Stopped) (H : T.Rules W.H) (hn : (T.mode w 0).named = false) {p c off n0 n1 : Nat} (hx : (p, off, n0, n1) ∈ inits) {sm' : Strength Rd} {v : Val} (h : W.Halts t i j ⟨mb c off, .read sm' (.wait (.parity (m % 2 == 0))) v⟩) {e : W.E} {j0 : Nat} {y : Ev Loc} (he : W.H.ev e = .own t (t, i) j0 y) (h242 : 242 ≤ W.pc t i) (hc : ld c = ld t.1)
    (hit : ∀ {a : W.E} {o : Nat}, W.H.In a (sm c o) → off ≤ o ∧ o < off + 8 → ¬W.H.IsInit a → W.H.Writes a → Sets W c off a ∨ ∃ m p, T.arr w m p a) (hf : ∀ {a : W.E}, T.Arr w a → W.H.fp a = mb c off) :
    (∃ m', m = m' + 1 ∧ ¬T.Filled w m') ∨ T.Filled w m := by
  by_cases ha : ∃ a, T.Arr w a
  · obtain ⟨a, ha⟩ := ha
    obtain ⟨z, hz⟩ := H.word w ⟨a, .inl ha⟩
    exact h.lap S H hz hn fun l => by rw [← hz.arr a ha l, Exec.In, hf ha]
  · left
    cases m with
    | zero => exact (h.fresh S hx he h242 hc fun h1 h2 h3 h4 => (hit h1 h2 h3 h4).resolve_right fun ⟨m, p, h5⟩ => ha ⟨_, m, p, h5⟩).elim
    | succ m =>
      refine ⟨m, rfl, fun hF => ?_⟩
      obtain ⟨a, h1⟩ := hF 0 (Mode.valid_slots (H.valid w m))
      exact ha ⟨a, _, _, h1⟩

/-- The first and the later laps of a stage's word, for who halts there. -/
theorem halt_stage (S : W.Stopped) (h : W.Halts t i j a) (hno : ¬W.AtMeet t i a) (hw : 4 ≤ wp t ∧ wp t ≤ 6) (hpc : W.pc t i ∈ stLs (wp t) (rk t)) :
    (∃ m', lapW (wp t) (stp W t i) = m' + 1 ∧ ¬(stageP W).Filled ⟨decide (wp t = 6), t.1, stp W t i % 5⟩ m') ∨ (stageP W).Filled ⟨decide (wp t = 6), t.1, stp W t i % 5⟩ (lapW (wp t) (stp W t i)) := by
  obtain ⟨-, -, rc, hr, hv, -⟩ := h.wait hno
  obtain ⟨o, sc, h4, h5⟩ := waits_in hw (rk_lt t) _ hpc
  obtain ⟨-, u0, u1, h6⟩ := stage_wait h4 h.lt h.past rfl hr hv
  obtain ⟨rfl, e, y, he⟩ := h.second hr h6
  have e1 : (stp W t i / 5 + if decide (wp t = 6) = true then 1 else 0) = lapW (wp t) (stp W t i) := by unfold lapW; split <;> simp_all
  rw [e1] at h
  have h242 : 242 ≤ W.pc t i := of_loops (P := fun w r => ∀ p ∈ stLs w r, 242 ≤ p) (by decide) hw (rk_lt t) _ hpc
  have hs : stp W t i % 5 < 5 := Nat.mod_lt _ (by decide)
  obtain ⟨p, hx⟩ : ∃ p, (p, (SW.off ⟨decide (wp t = 6), t.1, stp W t i % 5⟩), (if decide (wp t = 6) then 3 else 1), 2) ∈ inits := by
    have key : ∀ f, ∀ s < 5, ∃ y ∈ inits, y.2 = (SW.off ⟨f, 0, s⟩, (if f then 3 else 1), 2) := by decide
    obtain ⟨⟨p, r⟩, h1, h2⟩ := key (decide (wp t = 6)) _ hs
    exact ⟨p, by simp only at h2; subst h2; exact h1⟩
  refine h.ring S (stage_rules W) ?_ hx he h242 rfl (fun h1 h2 h3 h4 => stage_hit (told_all_right W) (w := ⟨_, _, _⟩) hs h1 h2 h3 h4) fun ⟨_, _, h⟩ => (stage_arrives h).2.2.2
  simp only [stageP]; split <;> rfl
end World
end Lachesis.MegaMoe
