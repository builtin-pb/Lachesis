import Kernels.MegaMoe.GateR
import Kernels.MegaMoe.Jobs2

/-!
# The tickets of all pairs, and the additions to the counters

A pair's first scheduler lane speaks for it. The tickets that these lanes have heard are the additions done, one for one, if every scheduler rests at a gate or behind its last draw. -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World Iv Gate Finset

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C} {N : Nat → Nat}

namespace World
/-- **A scheduler's lane rests at its record `F`**: all before is done, and it is one of the two gates' or lies behind them, not done itself unless its last draw is behind it. -/
structure AtRest (W : World k d C) (t : Thread k) (F : Nat) : Prop where
  warp : wp t = 7 ∧ rk t = 0
  le : F ≤ (W.runs t).length
  past : W.Past t F
  stop : W.pc t F < 2700 → F < (W.runs t).length → ¬W.Done t F
  at_ : 2674 ≤ W.pc t F
theorem behind_ok : ((List.range 2700).all fun q => (predR 14 q).all (Nat.blt · 2700)) = true := by decide +kernel
/-- Behind its last draw a scheduler stays. -/
theorem stays_behind {t : Thread k} (h : wp t = 7 ∧ rk t = 0) {F : Nat} (h0 : 2700 ≤ W.pc t F) : ∀ n, F + n ≤ (W.runs t).length → W.Past t (F + n) → 2700 ≤ W.pc t (F + n)
  | 0, _, _ => h0
  | n + 1, hi, hp => by
    by_contra hc
    have h1 := came_role (t := t) (i := F + n) hi hp (by change W.pc t (F + (n + 1)) < len; unfold len; omega)
    rw [h.1, h.2] at h1
    have h2 := List.all_eq_true.1 (List.all_eq_true.1 behind_ok _ (List.mem_range.2 (Nat.lt_of_not_le hc))) _ h1
    have h3 := stays_behind h h0 n (by omega) (hp.mono (by omega))
    rw [blt_dec, decide_eq_true_eq] at h2; omega
theorem AtRest.far {t : Thread k} {F i : Nat} (R : W.AtRest t F) (hi : i < (W.runs t).length) (hp : W.Past t i) (h : W.pc t i < 2674) : i < F := by
  rcases Nat.lt_trichotomy i F with h1 | h1 | h1
  · exact h1
  · subst h1; have := R.at_; omega
  · have h2 : W.Done t F := hp F h1
    by_cases h3 : W.pc t F < 2700
    · exact (R.stop h3 (by omega) h2).elim
    · have := stays_behind R.warp (Nat.le_of_not_lt h3) (i - F) (by omega) (by rw [show F + (i - F) = i by omega]; exact hp)
      rw [show F + (i - F) = i by omega] at this; omega

/-- The matrix and the queue of a draw at line `p` of block `c`. -/
def asks (c p : Nat) : Bool × Nat := (Nat.ble 2590 p, (c / 2 + if p = 1309 ∨ p = 2612 then 1 else 0) % 2)
/-- The ticket that an addition gives. -/
noncomputable def ticketOf (W : World k d C) (e : W.E) : Draw := match W.H.ev e with
  | .own v r _ _ => ((asks v.1 (W.pc v r.2)).1, (asks v.1 (W.pc v r.2)).2, match W.H.rv e with | .num x => x % 2 ^ 32 | _ => 0)
  | _ => (false, 0, 0)
theorem Tix.is {v : Thread k} {i p x : Nat} {e : W.E} (T : W.Tix v i p e x) : ticketOf W e = ((asks v.1 p).1, (asks v.1 p).2, x % 2 ^ 32) := by
  have h : W.H.rv e = .num x := by simp [Exec.rv, Exec.acc?, T.ev, Op.rv?, Op.mapR]
  unfold ticketOf
  rw [T.ev]; simp only [h, T.pc]
theorem tix_finite (W : World k d C) : {e : W.E | ∃ v i p x, W.Tix v i p e x}.Finite :=
  W.he.finite_noninitial.subset fun _ ⟨_, _, _, _, h⟩ => not_init_own h.ev
/-- All additions to the four counters. -/
noncomputable def drawAdds (W : World k d C) : Finset W.E := (tix_finite W).toFinset
theorem mem_drawAdds {e : W.E} : e ∈ drawAdds W ↔ ∃ v i p x, W.Tix v i p e x := by simp [drawAdds]

/-- Two tickets of one event are one. -/
theorem Tix.one {v v' : Thread k} {i i' p p' x x' : Nat} {e : W.E} (T : W.Tix v i p e x) (T' : W.Tix v' i' p' e x') : v = v' ∧ i = i' ∧ p = p' := by
  have := T.ev.symm.trans T'.ev
  injection this with h1 h2
  injection h2 with _ h2
  subst h1 h2
  exact ⟨rfl, rfl, T.pc.symm.trans T'.pc⟩
/-- A record has one. -/
theorem Tix.same {v : Thread k} {i p x p' x' : Nat} {e e' : W.E} (T : W.Tix v i p e x) (T' : W.Tix v i p' e' x') : e = e' := by
  obtain ⟨u, q, h, -⟩ := draw_rec T.lt T.past T.pc T.low
  exact own_one (List.getElem?_eq_getElem T.lt) (by rw [h]; rfl) T.ev T'.ev

/-- A thread at a draw is a scheduler's. -/
theorem Tix.sched {v : Thread k} {i p x : Nat} {e : W.E} (T : W.Tix v i p e x) : wp v = 7 ∧ rk v = 0 := by
  have key : ∀ p ∈ drawL, 24 ≤ p ∧ ∀ w < 16, ∀ r < 2, (roleAt p).testBit (2 * w + r) = true → w = 7 ∧ r = 0 := by decide +kernel
  obtain ⟨h1, h2⟩ := key p T.low
  exact h2 _ (W.wp_lt v) _ (rk_lt v) (T.pc ▸ role T.lt T.past (by rw [T.pc]; exact h1))

/-- From a draw a resting lane has gone on to the shuffle after it. -/
theorem Tix.goes {K p s v0 b : Nat} (hx : (K, p, s, v0, b) ∈ draws) {v : Thread k} {i x F : Nat} {e : W.E} (T : W.Tix v i p e x) (R : W.AtRest v F) : W.pc v (i + (s - p)) = s ∧ i + (s - p) < F := by
  have key : (s = p + 1 ∨ s = p + 2 ∧ plain (line (p + 1)).2 = true ∧ (line (p + 1)).2.holds = false) ∧ plain (line p).2 = true ∧ (line p).2.holds = false ∧ s < 2674 := by
    simp only [draws, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hx
    rcases hx with ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ <;> decide +kernel
  obtain ⟨h1, h2, h3, h4⟩ := key
  have step : ∀ {j q}, j < F → W.pc v j = q → plain (line q).2 = true → (line q).2.holds = false → q + 1 < 2674 → W.pc v (j + 1) = q + 1 ∧ j + 1 < F := fun {j q} hj hq g1 g2 g3 => by
    have hjl : j < (W.runs v).length := hj.trans_le R.le
    have g4 : W.pc v (j + 1) = W.pc v j + 1 := (W.nx (List.getElem?_eq_getElem hjl)).straight (g := (line q).1) (i := (line q).2) (congrArg line hq) g1 (.inl g2)
    refine ⟨by rw [g4, hq], lt_of_le_of_ne hj fun h => ?_⟩
    have := R.at_; rw [← h, g4, hq] at this; omega
  have hF := R.far T.lt T.past (by rw [T.pc]; rcases h1 with h1 | h1 <;> omega)
  obtain ⟨a1, a2⟩ := step hF T.pc h2 h3 (by rcases h1 with h1 | h1 <;> omega)
  rcases h1 with rfl | ⟨rfl, h5, h6⟩
  · rw [show p + 1 - p = 1 by omega]; exact ⟨a1, a2⟩
  · rw [show p + 2 - p = 1 + 1 by omega]; exact step a2 a1 h5 h6 h4

/-- Between a draw and its shuffle no round ends, and nobody is elected. -/
theorem Tix.quiet {K p s v0 b : Nat} (hx : (K, p, s, v0, b) ∈ draws) {v : Thread k} {i x F : Nat} {e : W.E} (T : W.Tix v i p e x) (R : W.AtRest v F) : cnt (W.st v) 1270 (i + (s - p)) = cnt (W.st v) 1270 i ∧ W.ρ v (i + (s - p)) (ans K 0) = ln v := by
  obtain ⟨g1, g2⟩ := T.goes hx R
  have D := draw_text hx
  obtain ⟨d1, d2, d3, d4, d5, d6, d7, d8⟩ := D.hd
  have h0 : ∀ m, i ≤ m → m < i + (s - p) → W.pc v m = p + (m - i) := fun m h1 h2 => by
    rcases Nat.lt_or_eq_of_le h1 with h1 | rfl
    · obtain ⟨-, e1⟩ := (W.way v).stretch (i := i + (s - p)) (by have := R.le; omega) g1 d6
      have := e1 (i + (s - p) - m) (by rw [d1]; omega)
      rw [show i + (s - p) - (i + (s - p) - m) = m by omega] at this
      exact this.trans (by omega)
    · rw [Nat.sub_self, Nat.add_zero]; exact T.pc
  refine ⟨cnt_same (Nat.le_add_right ..) fun m h1 h2 => ?_, ?_⟩
  · have := List.all_eq_true.1 D.no (m - i) (List.mem_range.2 (by omega))
    simp only [Bool.not_eq_true', beq_dec, decide_eq_false_iff_not] at this
    rw [show (W.st v m).pc = _ from h0 m h1 h2]; exact this
  · rw [(W.way v).hold_ans (K := K) (k := 0) (i := i) (j := i + (s - p)) (by decide) (by omega) (Nat.le_add_right ..) (by have := R.le; omega) fun m h1 h2 => by rw [show (W.st v m).pc = _ from h0 m h1 h2]; omega]
    exact (sole T.lt T.pc (W.clean T.past) D.so).2.2.2.2.2

/-- What lane `t` hears of a draw. -/
def HearsDraw (W : World k d C) (t : Thread k) (i : Nat) (e : W.E) : Prop := ∃ K p s v b, (K, p, s, v, b) ∈ draws ∧ W.pc t i = s ∧
  ∃ w i0 x, W.Tix w i0 p e x ∧ w.1 = t.1 ∧ wp w = wp t ∧ cnt (W.st w) 1270 i0 = cnt (W.st t) 1270 i ∧ W.ρ t (i + 1) (ans s 0) = x % 2 ^ 32 ∧ ln w = W.ρ t i (ans K 0)
theorem asks_num (c : Nat) : asks c 1287 = (false, c / 2 % 2) ∧ asks c 1309 = (false, 1 - c / 2 % 2) ∧ asks c 2590 = (true, c / 2 % 2) ∧ asks c 2612 = (true, 1 - c / 2 % 2) := by
  refine ⟨Prod.ext rfl ?_, Prod.ext rfl ?_, Prod.ext rfl ?_, Prod.ext rfl ?_⟩ <;> simp [asks] <;> omega
theorem HearsDraw.ticket {t : Thread k} {i : Nat} {e : W.E} (h : HearsDraw W t i e) : heardT W t i = [ticketOf W e] := by
  obtain ⟨K, p, s, v, b, hx, hs, w, i0, x, T, h1, h2, h3, h4, -⟩ := h
  obtain ⟨a1, a2, a3, a4⟩ := asks_num t.1
  rw [T.is, h1]
  unfold heardT; rw [hs, h4, Nat.mod_mod]
  simp only [draws, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hx
  rcases hx with ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ <;> simp only [hears, home, a1, a2, a3, a4]
theorem hears_at {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t (i + 1)) (h : heardT W t i ≠ []) : ∃ e, HearsDraw W t i e := by
  have : ∃ K p s v b, (K, p, s, v, b) ∈ draws ∧ W.pc t i = s := by
    by_contra h0
    apply h
    unfold heardT
    rw [quiet_none]
    by_contra h1
    simp only [quiet, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, not_not, Bool.or_eq_true, Nat.beq_eq] at h1
    rcases h1 with ((h1 | h1) | h1) | h1
    · exact h0 ⟨_, _, _, _, _, .head _, h1⟩
    · exact h0 ⟨_, _, _, _, _, .tail _ (.head _), h1⟩
    · exact h0 ⟨_, _, _, _, _, .tail _ (.tail _ (.head _)), h1⟩
    · exact h0 ⟨_, _, _, _, _, .tail _ (.tail _ (.tail _ (.head _))), h1⟩
  obtain ⟨K, p, s, v, b, hx, hs⟩ := this
  obtain ⟨w, i0, e, x, h1, h2, h3, h4, h5, h6, -⟩ := heard_draw hx hi hp hs
  exact ⟨e, K, p, s, v, b, hx, hs, w, i0, x, h1, h2, h3, h4, h5, h6⟩

/-- At a shuffle's round a lane is once. -/
theorem once_at {K p s v b : Nat} (hx : (K, p, s, v, b) ∈ draws) {t : Thread k} {i j : Nat} (hi : i < (W.runs t).length) (hj : j < (W.runs t).length) (h1 : W.pc t i = s) (h2 : W.pc t j = s) (h : cnt (W.st t) 1270 i = cnt (W.st t) 1270 j) : i = j := by
  rcases (draw_text hx).on with on | on <;> exact (W.way t).once_eq on hi hj (by rw [show (W.st t i).pc = s from h1]; simp) (by rw [show (W.st t j).pc = s from h2]; simp) h

/-- At a shuffle that is done each lane of the warp has been. -/
theorem joined {K p s v0 b : Nat} (hx : (K, p, s, v0, b) ∈ draws) {v t : Thread k} {i : Nat} (hi : i < (W.runs v).length) (hp : W.Past v (i + 1)) (hs : W.pc v i = s) (h1 : t.1 = v.1) (h2 : wp t = wp v) :
    ∃ j, j < (W.runs t).length ∧ W.Past t j ∧ W.pc t j = s ∧ (W.st t j).meets = (W.st v i).meets := by
  obtain ⟨x, q, a, e, m, l1, -⟩ := (draw_text hx).sh
  have hl : line (W.pc v i) = _ := (congrArg line hs).trans l1
  have hr := List.getElem?_eq_getElem hi
  have hd : W.Done v i := hp i (Nat.lt_succ_self i)
  have hf := W.all_good hr (by rw [hl]; rfl) hd (hp.mono (Nat.le_succ i))
  obtain ⟨told, pick, hs'⟩ := (W.nx hr).took hl hf
  simp only [Instr.step] at hs'
  replace hs' := bind_iff.1 hs'; obtain ⟨_, -, hs'⟩ := hs'
  replace hs' := bind_iff.1 hs'; obtain ⟨_, -, hs'⟩ := hs'
  replace hs' := bind_iff.1 hs'; obtain ⟨_, -, hs'⟩ := hs'
  obtain ⟨_, -, -, h3⟩ := meet_gives (by fullmask) hs' hf
  obtain ⟨sm, w, hw⟩ := meet_wait (by fullmask) hs' hf
  obtain ⟨f, h4⟩ := heard_all hr hd ⟨1, sm, w, hw⟩ h3 ⟨ln t, ln_lt t⟩
  obtain ⟨u, j, r', g1, g2, g3, g4, g5, g6, g7, -⟩ := offer_of hr hd ⟨1, sm, w, hw⟩ h3 h4
  obtain rfl : u = t := Prod.ext (g1.trans h1.symm) (Fin.ext (by have := g2.trans h2.symm; simp only at g3; unfold wp ln at *; omega))
  exact ⟨j, (List.getElem?_eq_some_iff.1 g4).1, g5, (g7.trans (meet_site hs' hf h4)).trans hs, g6⟩

/-- A lane that was elected for the round that `t` hears of drew its ticket. -/
theorem HearsDraw.by_ {K p s v0 b : Nat} (hx : (K, p, s, v0, b) ∈ draws) {t v w : Thread k} {j i i0 x x' F : Nat} {e e' : W.E} (T : W.Tix v i p e x) (T' : W.Tix w i0 p e' x') (R : W.AtRest v F) (h1 : w.1 = v.1) (h2 : wp w = wp v) (h3 : ln w = ln v) (h4 : cnt (W.st w) 1270 i0 = cnt (W.st v) 1270 i) : e' = e := by
  obtain rfl : w = v := Prod.ext h1 (Fin.ext (by unfold wp ln at *; omega))
  obtain ⟨a1, a2⟩ := T.goes hx R
  obtain ⟨b1, b2⟩ := T'.goes hx R
  have := once_at hx (by have := R.le; omega) (by have := R.le; omega) b1 a1 (by rw [(T'.quiet hx R).1, (T.quiet hx R).1, h4])
  obtain rfl : i0 = i := by omega
  exact T'.same T

/-- **Each addition is heard by its pair's lane** `t`, if both lanes rest. -/
theorem heard_by {v t : Thread k} {i p x F F' : Nat} {e : W.E} (T : W.Tix v i p e x) (R : W.AtRest v F) (R' : W.AtRest t F') (h1 : t.1 = v.1) (h2 : wp t = 7) : ∃ j < F', HearsDraw W t j e := by
  obtain ⟨K, s, v0, b, hx⟩ : ∃ K s v0 b, (K, p, s, v0, b) ∈ draws := by
    have := T.low
    simp only [drawL, List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with rfl | rfl | rfl | rfl <;> exact ⟨_, _, _, _, by unfold draws; find⟩
  obtain ⟨g1, g2⟩ := T.goes hx R
  have hil : i + (s - p) < (W.runs v).length := g2.trans_le R.le
  have h7 : wp t = wp v := h2.trans T.sched.1.symm
  obtain ⟨j, j1, j2, j3, j4⟩ := joined hx hil (R.past.mono g2) g1 h1 h7
  have hs : s < 2674 := by simp only [draws, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hx; omega
  have hj := R'.far j1 j2 (by omega)
  have hm : (line s).2.mask.isSome := by obtain ⟨_, _, _, _, _, l1, -⟩ := (draw_text hx).sh; rw [l1]; rfl
  obtain ⟨w, i0, e', x', t1, t2, t3, t4, t5, t6, -⟩ := heard_draw hx j1 (R'.past.mono hj) j3
  have hv := R.past.mono g2.le
  have e1 := same_at h1.symm h7.symm j1 hil j2 hv (g1.trans j3.symm) (by rw [j3]; exact hm) j4.symm (draw_text hx).un.1
  obtain ⟨⟨hT, -⟩, -⟩ := (prem W).meet ⟨h1, h7⟩ j1 hil j2 hv (W.clean j2) (W.clean hv) (by rw [j3]; exact hm) (by rw [g1]; exact hm) trivial j4
  obtain ⟨q1, q2⟩ := T.quiet hx R
  have := HearsDraw.by_ (t := t) (j := j) hx T t1 R (t2.trans h1) (t3.trans h7) (by rw [t6, e1, q2]) (by rw [t4, hT.cnt 1270 (draw_text hx).un.2, q1])
  subst this
  exact ⟨j, hj, K, p, s, v0, b, hx, j3, w, i0, x', t1, t2, t3, t4, t5, t6⟩
/-- Whoever hear of one addition are of one pair, and a lane hears of it once. -/
theorem HearsDraw.one {t t' : Thread k} {i i' : Nat} {e : W.E} (hi : i < (W.runs t).length) (hi' : i' < (W.runs t').length) (h : HearsDraw W t i e) (h' : HearsDraw W t' i' e) : t.1 = t'.1 ∧ (t = t' → i = i') := by
  obtain ⟨K, p, s, v, b, hx, hs, w, i0, x, T, h1, h2, h3, h4, h5⟩ := h
  obtain ⟨K', p', s', v', b', hx', hs', w', i0', x', T', h1', h2', h3', h4', h5'⟩ := h'
  obtain ⟨rfl, rfl, rfl⟩ := T.one T'
  refine ⟨h1.symm.trans h1', ?_⟩
  rintro rfl
  obtain rfl : s = s' := by
    simp only [draws, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hx hx'; omega
  exact once_at hx hi hi' hs hs' (h3.symm.trans h3')
/-- And at one record hears of one. -/
theorem HearsDraw.only {t : Thread k} {i : Nat} {e e' : W.E} (h : HearsDraw W t i e) (h' : HearsDraw W t i e') (R : ∀ v : Thread k, wp v = 7 → rk v = 0 → ∃ F, W.AtRest v F) : e = e' := by
  obtain ⟨K, p, s, v, b, hx, hs, w, i0, x, T, h1, h2, h3, h4, h5⟩ := h
  obtain ⟨K', p', s', v', b', hx', hs', w', i0', x', T', h1', h2', h3', h4', h5'⟩ := h'
  obtain ⟨rfl, rfl⟩ : K = K' ∧ p = p' := by
    simp only [draws, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hx hx'; omega
  obtain ⟨F, hF⟩ := R w' T'.sched.1 T'.sched.2
  exact HearsDraw.by_ (t := t) (j := i) hx' T' T hF (h1.trans h1'.symm) (h2.trans h2'.symm) (h5.trans h5'.symm) (h3.trans h3'.symm)

/-! ## The sum over the pairs -/

/-- Lanes that speak for the pairs: one of each scheduler. -/
def Speak (f : Fin 74 → Thread k) : Prop := ∀ s, (f s).1.val = 2 * s.val ∧ wp (f s) = 7
theorem Speak.is {f : Fin 74 → Thread k} (H : Speak f) (s : Fin 74) : rk (f s) = 0 ∧ home (f s) = s.val % 2 := by
  have := (H s).1; unfold rk home; omega
theorem speakers (W : World k d C) : ∃ f : Fin 74 → Thread k, Speak f :=
  ⟨fun s => (⟨2 * s.val, by have := W.set.nctas; omega⟩, ⟨224, by have := W.set.nthreads; omega⟩), fun _ => ⟨rfl, (by decide : 224 / 32 = 7)⟩⟩

theorem count_tickets (P : Draw → Prop) [DecidablePred P] (t : Thread k) : ∀ F, (tickets W t F).countP (fun x => P x) = ((range F).filter fun i => ∃ y ∈ heardT W t i, P y).card
  | 0 => rfl
  | F + 1 => by
    rw [tickets, List.countP_append, count_tickets P t F, range_add_one, filter_insert]
    have h1 : heardT W t F = [] ∨ ∃ y, heardT W t F = [y] := by unfold heardT; split <;> simp
    rcases h1 with h | ⟨y, h⟩
    · rw [h, ite_eq_right (by simp)]; rfl
    · rw [h]
      by_cases hP : P y
      · rw [ite_eq_left ⟨y, by simp, hP⟩, card_insert_of_notMem (by simp)]; simp [hP]
      · rw [ite_eq_right (by simpa using hP)]; simp [hP]

/-- **All that the pairs have heard is all that was added**, each ticket once. -/
theorem heard_adds {f : Fin 74 → Thread k} (H : Speak f) {F : Thread k → Nat} (R : ∀ t : Thread k, wp t = 7 → rk t = 0 → W.AtRest t (F t)) (P : Draw → Prop) [DecidablePred P] :
    ∑ s, (tickets W (f s) (F (f s))).countP (fun x => P x) = ((drawAdds W).filter fun e => P (ticketOf W e)).card := by
  classical
  simp only [count_tickets]
  rw [← card_sigma]
  have rest : ∀ s, W.AtRest (f s) (F (f s)) := fun s => R _ (H s).2 (H.is s).1
  have ex : ∀ x ∈ univ.sigma fun s => (range (F (f s))).filter fun i => ∃ y ∈ heardT W (f s) i, P y, x.2 < F (f x.1) ∧ ∃ e, HearsDraw W (f x.1) x.2 e ∧ P (ticketOf W e) := fun x hx => by
    obtain ⟨h1, y, h2, h3⟩ := mem_filter.1 (mem_sigma.1 hx).2
    have h1 := mem_range.1 h1
    obtain ⟨e, he⟩ := hears_at (h1.trans_le (rest _).le) ((rest _).past.mono h1) (List.ne_nil_of_mem h2)
    refine ⟨h1, e, he, ?_⟩
    rw [he.ticket, List.mem_singleton] at h2; exact h2 ▸ h3
  refine card_bij (fun x hx => (ex x hx).2.choose) (fun x hx => ?_) (fun x hx x' hx' h => ?_) fun e he => ?_
  · obtain ⟨h1, h2⟩ := (ex x hx).2.choose_spec
    obtain ⟨K, p, s, v, b, -, -, w, i0, y, T, -⟩ := h1
    exact mem_filter.2 ⟨mem_drawAdds.2 ⟨w, i0, p, y, T⟩, h2⟩
  · have h1 := (ex x hx).2.choose_spec.1
    have h2 := (ex x' hx').2.choose_spec.1
    change (ex x hx).2.choose = (ex x' hx').2.choose at h
    rw [← h] at h2
    obtain ⟨h3, h4⟩ := h1.one ((ex x hx).1.trans_le (rest _).le) ((ex x' hx').1.trans_le (rest _).le) h2
    have h5 : x.1 = x'.1 := Fin.ext (by have := congrArg Fin.val h3; rw [(H _).1, (H _).1] at this; omega)
    exact Sigma.ext h5 (heq_of_eq (h4 (congrArg f h5)))
  · obtain ⟨h1, h2⟩ := mem_filter.1 he
    obtain ⟨v, i, p, y, T⟩ := mem_drawAdds.1 h1
    obtain ⟨v1, v2⟩ := T.sched
    have hs : v.1.val / 2 < 74 := by have := W.set.cta v; omega
    have hv : (f ⟨v.1.val / 2, hs⟩).1 = v.1 := Fin.ext (by rw [(H _).1]; unfold rk at v2; simp only; omega)
    obtain ⟨j, j1, j2⟩ := heard_by T (R v v1 v2) (rest ⟨v.1.val / 2, hs⟩) hv (H _).2
    have hx : (⟨⟨v.1.val / 2, hs⟩, j⟩ : Σ _ : Fin 74, Nat) ∈ univ.sigma fun s => (range (F (f s))).filter fun i => ∃ y ∈ heardT W (f s) i, P y :=
      mem_sigma.2 ⟨mem_univ _, mem_filter.2 ⟨mem_range.2 j1, _, by rw [j2.ticket]; exact List.mem_singleton.2 rfl, h2⟩⟩
    exact ⟨_, hx, (ex _ hx).2.choose_spec.1.only j2 fun t a b => ⟨_, R t a b⟩⟩
end World
end Lachesis.MegaMoe
#print axioms Lachesis.MegaMoe.World.heard_adds
