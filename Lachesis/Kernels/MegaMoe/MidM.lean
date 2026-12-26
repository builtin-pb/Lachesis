import Kernels.MegaMoe.MidI
import Kernels.MegaMoe.MidH

/-! # The results are safe -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World Iv

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C} {N : Nat → Nat}

theorem last_tabs : domOk 5475 [(5476, 5508)] = true ∧ line 5475 = (none, .fence (.proxy (.sp .global))) ∧ (∃ dst src n mb, line 5507 = (none, .cpBulk .cluster (.sp .global) dst src (.bytes n) mb none false)) ∧ ((List.range 32).all fun j => !(roleAt 5507).testBit j || Nat.ble 16 j) = true ∧ (∀ x ∈ Epi.outG, tab [(0, 248, 0), (1170, 1177, 0), (1184, 1189, 0), (2731, 2738, 0), (2739, 5407, 0), (5407, 5431, 1)] x.1 = some 0) ∧ (∀ q < len, potOk (tab [(0, 248, 0), (1170, 1177, 0), (1184, 1189, 0), (2731, 2738, 0), (2739, 5420, 0), (5420, 5873, 1)]) [(5419, 1)] q = true) := ⟨by decide +kernel, rfl, ⟨_, _, _, _, rfl⟩, by decide +kernel, by decide +kernel, tab_ok (by decide +kernel)⟩
theorem outB_inj {v s r l z v' s' r' l' z' : Nat} (h : Epi.outB v s r (16 * l + z) = Epi.outB v' s' r' (16 * l' + z')) (hs : s ≤ 7) (hr : r < 2) (hl : l < 16) (hz : z < 16) (hs' : s' ≤ 7) (hr' : r' < 2) (hl' : l' < 16) (hz' : z' < 16) : v = v' ∧ s = s' ∧ r = r' ∧ l = l' := by
  unfold Epi.outB at h; omega
theorem place_inj' {b w l c b' w' l' c' : Nat} (h : 240 * b + (2 * (w % 4) + l / 16 + 120 * ((w - 8) / 4) + c) = 240 * b' + (2 * (w' % 4) + l' / 16 + 120 * ((w' - 8) / 4) + c')) (hw : 8 ≤ w ∧ w < 16) (hw' : 8 ≤ w' ∧ w' < 16) (hl : l < 32) (hl' : l' < 32) (hc : c ≤ 112 ∧ 8 ∣ c) (hc' : c' ≤ 112 ∧ 8 ∣ c') (h16 : l % 16 = l' % 16) : b = b' ∧ w = w' ∧ l = l' ∧ c = c' := by
  obtain ⟨h1, m, rfl⟩ := hc
  obtain ⟨h1', m', rfl⟩ := hc'
  omega

namespace World
/-- A store of results, in its task. -/
structure PutsOut (W : World k d C) (l : Loc) (o : Nat) (e : W.E) (t : Thread k) (i n b s x z : Nat) (g : Nat × Nat × Nat × Nat × Nat) : Prop where
  lt : i < (W.runs t).length
  past : W.Past t i
  line : W.pc t i = g.1
  one : g ∈ Epi.outG
  own : Puts1 W l e t i
  warp : 8 ≤ wp t
  rnd_ : rnd W t i = n + 1
  job : Job W t.1 n 2 b s
  few : s ≤ 7
  row : W.At (240 * b + (2 * (wp t % 4) + ln t / 16 + 120 * ((wp t - 8) / 4) + g.2.2.2.2)) x
  byte : z < 16 ∧ o = Epi.outB x s (rk t) (16 * (ln t % 16) + z)

/-- **Two such stores to one byte are one.** -/
theorem PutsOut.eq {l : Loc} {o : Nat} {e e' : W.E} {t t' : Thread k} {i n b s x z i' n' b' s' x' z' : Nat} {g g' : Nat × Nat × Nat × Nat × Nat} (h : PutsOut W l o e t i n b s x z g) (h' : PutsOut W l o e' t' i' n' b' s' x' z' g') (hl : W.H.In e l) : e = e' := by
  obtain ⟨rfl, rfl, e3, e4⟩ := outB_inj (h.byte.2.symm.trans h'.byte.2) h.few (rk_lt t) (Nat.mod_lt _ (by decide)) h.byte.1 h'.few (rk_lt t') (Nat.mod_lt _ (by decide)) h'.byte.1
  obtain ⟨-, o2, o3, -, -, o6, -, -, o9, o10, o11, -⟩ := out_tab _ h.one
  obtain ⟨-, o2', o3', -⟩ := out_tab _ h'.one
  obtain ⟨rfl, k1, k2, k3⟩ := place_inj' (row_place h.row h'.row).1 ⟨h.warp, W.wp_lt t⟩ ⟨h'.warp, W.wp_lt t'⟩ (ln_lt t) (ln_lt t') ⟨o2, o3⟩ ⟨o2', o3'⟩ e4
  obtain rfl := out_same _ h.one _ h'.one k3
  obtain ⟨j1, rfl⟩ := job_once h.job h'.job (by decide)
  obtain rfl : t = t' := thr_ext (pair_one j1 (r := rk t) rfl e3.symm) k1 k2
  have r1 := (Epi.rnd_line h.lt h.past (by rw [h.line]; exact o6)).1
  have r2 := (Epi.rnd_line h'.lt h'.past (by rw [h'.line]; exact o6)).1
  obtain rfl : i = i' := Epi.once h.lt h'.lt h.line h'.line o9 o10 o11 (by have := h.rnd_; have := h'.rnd_; change Epi.tk W t i = Epi.tk W t i'; omega)
  obtain ⟨fp, m, hev⟩ := h.own.ev
  exact h'.own.one hev (by simpa [Exec.In, Exec.fp, hev, Ev.fp] using hl)

/-- **The last copy of a row comes after all stores of results.** -/
theorem PutsOut.read {l : Loc} {o : Nat} {e y : W.E} {t u : Thread k} {i n b s x z j : Nat} {g : Nat × Nat × Nat × Nat × Nat} {c : Access Loc W.E .unit} (h : PutsOut W l o e t i n b s x z g) (I : InDev W y u j c) (hy : W.pc u j = 5507) (hne : e ≠ y) : W.H.Cause e y := by
  obtain ⟨-, -, -, a1, a2, a3, -⟩ := h.own.facts
  obtain ⟨fp, m, hev⟩ := h.own.ev
  obtain ⟨i0, h1, A, h2, -, h4⟩ := I.ev
  have hj := ev_lt h2
  have hp := past_of h2
  have T := W.way u
  obtain ⟨d1, d2, -, d4, d5, d3⟩ := last_tabs
  obtain ⟨q, q1, q2, -⟩ := T.since_dom d1 hj.le (by change within _ (W.pc u j) = true; rw [hy]; decide) (T.pc_lt hj)
  have q2 : W.pc u q = 5475 := q2
  obtain ⟨f, hf⟩ := fence_there h2 q1 ((congrArg MegaMoe.line q2).trans d2)
  have hwu : 8 ≤ wp u := by
    have h1 := role hj hp (by omega)
    have h2 := List.all_eq_true.1 d4 (2 * wp u + rk u) (List.mem_range.2 (by have := W.wp_lt u; have := rk_lt u; omega))
    rw [← hy, h1] at h2
    simp only [Bool.not_true, Bool.false_or, ble_dec, decide_eq_true_eq] at h2
    have := rk_lt u; omega
  have fore : Fore W t i := by
    unfold Fore
    have := h.warp
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    have o := out_tab _ h.one
    have o7 := o.2.2.2.2.2.2.1; have o8 := o.2.2.2.2.2.2.2.1
    have hl := h.line
    refine ⟨?_, by omega⟩
    have := (W.way t).pot ep_6 h.lt.le (a := 0) ((W.way t).pc_lt h.lt) (by change tab _ (W.pc t i) = _; rw [hl]; exact d5 _ h.one)
    simpa [weigh] using this
  have aft : Aft W u q := by
    refine .inr ⟨hwu, ?_⟩
    have := T.pot d3 (show q ≤ (W.runs u).length by omega) (a := 1) (T.pc_lt (by omega)) (by change tab _ (W.pc u q) = _; rw [q2]; decide)
    simpa [weigh] using this
  have hc : W.H.tcgen05 f = false := by simp [Exec.tcgen05, hf]
  exact I.behind hne ⟨e, .refl, .refl⟩ (.inl a2) (grid_cross hev hf fore aft a3 hc) hf (by simp [Exec.issueOf, h1]) (path hf h2 (.inl q1) hc (by simp [Exec.tcgen05, h2, h4]))

/-- **The results are safe.** -/
theorem safe_results (TN : Totals W N) : SafeBuf W 300532992 371311872 := by
  intro o l h1 h2 ho
  have hR : Midway o := ⟨by omega, h2⟩
  obtain ⟨a, _, _, _, _, hla⟩ := allocLoc_byte ho
  have at_ : ∀ {o'}, k.allocLoc 1 (bufA k + o') = some l → o = o' := fun h => by have := KLaunch.allocLoc_inj h ho; omega
  refine safe_dev ho h2 (fun e => (∃ t i n b s x z g, PutsOut W l o e t i n b s x z g) ∨ ∃ t i c, InDev W e t i c ∧ W.pc t i = 5507 ∧ ∃ v, c.op = .read .weak (.feed .src) v) (fun {e} hi hm hl => ?_) (fun {e} h => ?_) (fun {e} h _ hw => ?_) (fun {e x} h h' hl _ hw hne _ => ?_)
  · rcases mid_use TN hi hl ho hR with ⟨t, i, hil, hp, hm, P⟩ | ⟨i0, c, he⟩
    · left
      have hOf := P.facts.2.2.2.2.2.2.1
      rcases mid_forms.2 _ hm with ⟨h, v, hx⟩ | ⟨br, H, v, c, hx⟩
      · exfalso
        obtain ⟨n, b, s, y, -, -, a1, a2, a3, a4, a5, -, -, a6⟩ := Epi.sca_is TN hOf hx rfl hl
        obtain ⟨z, z1, z2⟩ := a6 l hl
        have := at_ z2
        have h3 := W.wp_lt t
        have := (scaB_room (y := y) a1 a2 (rk_lt t) (by have := (sca_row hx hx).1; dsimp only at this; omega) z1).2
        omega
      · obtain ⟨n, b, s, b1, b2, b3, b4, b5, -, b6, b7⟩ := Epi.out_is TN hOf hx rfl hl
        have hA := out_row_is TN hil hp hx rfl b1 b2 b5 b7
        obtain ⟨z, z1, z2⟩ := b6 l hl
        have h17 := (row_place hA hA).2
        rw [Nat.min_eq_left (by omega)] at z2
        exact ⟨t, i, n, b, s, _, z, _, hil, hp, rfl, hx, P, b5, b1, b2, b4, hA, z1, at_ z2⟩
    · right
      subst hla
      obtain ⟨t, i, y, g1, hil, hp, g⟩ := mid_copy TN he hl ho hR
      rcases g with ⟨g2, g3, -⟩ | ⟨g2, g⟩
      · exfalso
        obtain ⟨n, b, s, -, -, a3, a4, -, a6⟩ := Epi.mid_is TN (x := e) (u := t) ⟨i0, 0, y, g1, .inr (by simp [Exec.issueOf, he])⟩ (by simpa [Exec.Writes, Exec.acc?, he] using g2) g3
        obtain ⟨y, z, b1, b2, b3, b4⟩ := (a6 _).1 hl
        have := at_ b4
        have := (cp_row g3 g3).1
        have := W.wp_lt t; have := rk_lt t
        unfold Epi.midB at *; omega
      · rcases g with ⟨g3, g4, z, z1, q, q1, g5⟩ | ⟨g3, g4, z, z1, q, q1, g5⟩ | ⟨g4, g5⟩
        · have := step_low hil hp (by omega); omega
        · have := step_low hil hp (by omega); omega
        · obtain ⟨-, -, ⟨dst, src, n, mb, hln⟩, -⟩ := last_tabs
          obtain ⟨I, v, hop⟩ := bulk_read TN he g1 g2 (g4 ▸ hln) (.inl ⟨_, rfl⟩)
          exact ⟨t, i, c, I, g4, v, hop⟩
  · rcases h with ⟨_, _, _, _, _, _, _, _, P⟩ | ⟨_, _, _, I, -⟩
    · exact P.own.facts.1
    · exact I.data
  · rcases h with ⟨_, _, _, _, _, _, _, _, P⟩ | ⟨_, _, _, I, -, v, hop⟩
    · exact P.own.facts.2.2.1
    · obtain ⟨i0, h, -⟩ := I.ev
      simp [Exec.Writes, Exec.acc?, h, hop, Op.writes] at hw
  · rcases h with ⟨t, i, n, b, s, x1, z, g, P⟩ | ⟨_, _, _, I, -, v, hop⟩
    · rcases h' with ⟨t', i', n', b', s', x1', z', g', P'⟩ | ⟨u, j, c, I, hy, -⟩
      · exact absurd (P.eq P' hl) hne
      · exact .inl (P.read I hy hne)
    · obtain ⟨i0, h, -⟩ := I.ev
      simp [Exec.Writes, Exec.acc?, h, hop, Op.writes] at hw
end World
end Lachesis.MegaMoe
#print axioms Lachesis.MegaMoe.World.safe_results
