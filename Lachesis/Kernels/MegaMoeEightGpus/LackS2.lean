import Kernels.MegaMoeEightGpus.LackN
import Kernels.MegaMoeEightGpus.Jobs16

/-! # Tickets that have been drawn, where a kernel has stopped, and in which order their tasks are told

Whoever has drawn a ticket has gone on to its warp's shuffle; so each lane of the warp that stands has heard it (`draw_heard`), and a first product heard has been told (`drawn_told`): none stands between. After a second product of tile `b` only first products of later tiles are told (`first_low`): the gate was opened by draws past the tile. -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World Arith

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C} {t u v w : Thread k} {i j n iv iw : Nat}

/-- How often a scheduler's lane has been at the election before a draw, less how often at the shuffle behind it. -/
def drawTab (K s : Nat) : List (Nat × Nat × Int) := [(0, 27, 0), (117, 122, 0), (138, 143, 0), (277, 286, 0), (1088, 1090, 0), (1102, 1106, 0)] ++
  (if K < 1211 then [(1107, K + 1, 0), (K + 1, s + 1, 1), (s + 1, 1211, 0), (2626, 3249, 0)] else [(1107, 1211, 0), (2626, K + 1, 0), (K + 1, s + 1, 1), (s + 1, 3249, 0)]) ++ [(6486, 6487, 0)]
def drawOk (d : Pull_) : Bool := d.two || tabX 16384 [] (drawTab d.K (d.p + 1)) (vs [d.K] [d.p + 1]) && (standLs.all fun q => !(roleAt q).testBit 14 || decide (tab (drawTab d.K (d.p + 1)) q = some 0)) &&
  decide (tab (drawTab d.K (d.p + 1)) (d.p + 1) = some 1) && together d.K && together (d.p + 1) && (line d.K).2.mask.isSome && !waitK (line d.K).2 && (line (d.p + 1)).2.mask.isSome && !waitK (line (d.p + 1)).2 && (line d.p).2.mask.isNone && !waitK (line d.p).2 && Nat.blt (d.p + 1) 6486
theorem pulls_pass : ∀ d ∈ pulls, drawOk d = true := by decide +kernel

namespace World
/-- **Every ticket drawn for a first product is heard by the lanes of the drawer's warp that stand.** -/
theorem draw_heard (S : W.Stuck) {d : Pull_} (hd : d ∈ pulls) (h2 : d.two = false) {e : W.E} (he : e ∈ W.drawsOf d.m d.two (d.side (home w))) {y : Ev Loc} (hev : W.H.ev e = .own w (w, i) 0 y) (hpc : W.pc w i = d.p) (hv : W.Stands v iv) (hm : Mate w v) :
    (d.two, d.side (home w), W.rank_ d.m d.two (d.side (home w)) e) ∈ W.tickets v d.m iv := by
  have T : Sums W := S.tot.toSums
  have U := S.uses
  have O := S.opened
  have hi := ev_len hev
  have hp := past_of hev
  obtain ⟨hdm, hdp⟩ := pulls_low d hd
  obtain ⟨h7, h0⟩ := draw_who hi hp (by omega)
  have ok := pulls_pass d hd
  unfold drawOk at ok
  rw [h2] at ok
  simp only [Bool.false_or, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, blt_dec, Option.isNone_iff_eq_none] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨k1, k2⟩, k3⟩, k4⟩, k5⟩, k6⟩, k7⟩, k8⟩, k9⟩, k10⟩, k11⟩, k12⟩ := ok
  have hF := pull_first hd hi hp hpc
  have n1 := pull_next hd hi hpc
  have at_ : ∀ {u : Thread k} {x : Nat} {z : Int}, wp u = 7 → rk u = 0 → x ≤ (W.runs u).length → W.Past u x → W.pc u x < 6503 → tab (drawTab d.K (d.p + 1)) (W.pc u x) = some z → (cnt (W.st u) d.K x : Int) - cnt (W.st u) (d.p + 1) x = z := fun {u x z} a b c e f g => by
    have := vs_at k1 (by simp) (by simp) (bit14 a b) shuns_nil c e g f
    rwa [cntL_one, cntL_one] at this
  -- the lane that has drawn it is past the shuffle
  have past : i + 2 ≤ (W.runs w).length ∧ W.Past w (i + 2) := by
    rcases S.stands w with h | ⟨iw, jw, a, hh⟩
    · obtain ⟨n0, hn0⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.1 (left_by S.toStopped h))
      obtain ⟨m, m1, m2, -⟩ := (W.way w).last_visit hn0
      have m2 : W.pc w m = 6486 := m2
      have h3 : i ≤ m := (show W.Stands w m from .inr ⟨m1, h.1.mono m1.le, m2⟩).upto hev
      have h4 : i ≠ m := by rintro rfl; omega
      have h5 : i + 1 ≠ m := by rintro rfl; omega
      exact ⟨by omega, h.1.mono (by omega)⟩
    · have hle := hh.lt
      have h3 : i ≤ iw := by rcases hh.last hev with h | h <;> omega
      by_cases hat : W.AtMeet w iw a
      · have hmk := (hh.met hat).1
        have h4 : i ≠ iw := by rintro rfl; rw [hpc, k10] at hmk; cases hmk
        have h5 : i + 1 ≠ iw := by
          rintro rfl
          obtain ⟨u, iu, ju, au, g1, g2, g3, g4⟩ := mate_halts S.toStopped _ hh hat rfl
          have r : W.Rests u iu := ⟨ju, au, g2, g3⟩
          have hs : W.Stands u iu := .inl r
          have u7 : wp u = 7 := g1.2 ▸ h7
          have u0 : rk u = 0 := by unfold rk at h0 ⊢; rw [← g1.1]; exact h0
          have a1 := r.ahead1 g1 ⟨k4, k6, k7⟩ hh.lt.le hh.past
          have a2 := g4 _ k5
          have b1 := at_ h7 h0 hh.lt.le hh.past (by rw [n1]; omega) (by rw [n1]; exact k3)
          have b2 := at_ (z := 0) u7 u0 hs.lt.le hs.past (stand_lt hs).2 (by
            have h6 := role hs.lt hs.past (stand_lt hs)
            rw [u7, u0] at h6
            have := List.all_eq_true.1 k2 _ (stands_in hs)
            rw [show (roleAt (W.pc u iu)).testBit 14 = true from h6] at this
            simpa using this)
          omega
        exact ⟨by omega, hh.past.mono (by omega)⟩
      · have hwt := (hh.wait hat).1
        have h4 : i ≠ iw := by rintro rfl; rw [hpc, k11] at hwt; cases hwt
        have h5 : i + 1 ≠ iw := by rintro rfl; rw [n1, k9] at hwt; cases hwt
        exact ⟨by omega, hh.past.mono (by omega)⟩
  -- what it has heard there is its own draw
  have mk1 : (line (W.pc w (i + 1))).2.mask.isSome := by rw [n1]; exact k8
  obtain ⟨w', j, e1, g1, g2, g3, g4, g5, g6, g7, g8, g9⟩ := heard_draw U O hd (t := w) (i := i + 1) past.1 past.2 n1
  obtain rfl : w' = w := first_one W g1 g2 hF
  have m1 := meets_next (show i + 1 < _ from past.1) past.2 mk1
  have hji : j = i := by
    rcases Nat.lt_trichotomy j i with h | h | h
    · have m2 := meets_next (show j + 1 < _ by omega) (past.2.mono (by omega)) (by rw [g7]; exact k8)
      have m3 := meets_up (show j + 1 + 1 ≤ i + 1 by omega) (by omega) (past.2.mono (by omega))
      omega
    · exact h
    · have m3 := meets_up (show i + 1 + 1 ≤ j + 1 by omega) g3.le g4
      omega
  subst hji
  have hq := side_lt d w'
  have hx : ∃ d' ∈ pulls, d'.m = d.m ∧ d'.two = d.two := ⟨d, hd, rfl, rfl⟩
  have he1 := draw_ev hd g8 g6
  have k6' := one_rank U T O hdm hq hx he he1 hev g8
  have few := few_draws U T O hdm hx _ hq
  have mem : (d.two, d.side (home w'), W.rank_ d.m d.two (d.side (home w')) e) ∈ W.tickets w' d.m (j + 1 + 1) := by
    refine List.mem_append_right _ ?_
    rw [heard_at hd n1, List.mem_singleton, g9, Nat.mod_mod, ← k6', Nat.mod_eq_of_lt ((rank_lt he).trans few)]
  have hv7 : wp v = 7 := hm.2 ▸ h7
  have hv0 : rk v = 0 := by unfold rk at h0 ⊢; rw [← hm.1]; exact h0
  exact (sched_most S hv7 hv0 hv hm past.1 past.2 d.m).subset mem

/-- **A first product's ticket, once drawn, has been told** to both blocks of a pair. -/
theorem drawn_told (S : W.Stuck) {kd c q : Nat} (hk : kd = 1 ∨ kd = 3) (hq : q < 2) (hc : c < (W.drawsOf (loopOf kd) false q).card) (hl : c < Arith.lim (blksOf k C (loopOf kd)) false) :
    ∃ (t : Thread k) (n : Nat), wp t = 7 ∧ rk t = 0 ∧ ∀ c', ld c' = t.1.val → W.Tasked c' n kd (c / 12) (sliceOf false q c) := by
  have T : Sums W := S.tot.toSums
  have U := S.uses
  have O := S.opened
  have hk4 : kd = 1 ∨ kd = 2 ∨ kd = 3 ∨ kd = 4 := by omega
  have h2f : twoOf kd = false := by rcases hk with rfl | rfl <;> rfl
  obtain ⟨hm3, hx⟩ := task_loop hk4
  rw [h2f] at hx
  obtain ⟨e, he, hrk⟩ := has_draw U O hm3 hq hx hc
  obtain ⟨d, hd, t, i, x, h1, hdm, hdt, hdq, hpc, hi, hp⟩ := mem_draws.1 he
  obtain ⟨h7, h0⟩ := draw_who hi hp (by have := (pulls_low d hd).2; omega)
  obtain ⟨v, iv, hmv, hs⟩ := some_stands S.toStopped t
  have v7 : wp v = 7 := hmv.2 ▸ h7
  have v0 : rk v = 0 := by unfold rk at h0 ⊢; rw [← hmv.1]; exact h0
  have hin := draw_heard S hd hdt (w := t) (by rw [hdm, hdt, hdq]; exact he) h1 hpc hs hmv
  rw [hdm, hdt, hdq, hrk] at hin
  -- where its last turn has ended, it is one of the tasks told
  obtain ⟨J, hJ, hpJ, p, hp1, hp2⟩ : ∃ J ≤ (W.runs v).length, W.Past v J ∧ ∃ p, (goods (blksOf k C (loopOf kd)) (W.tickets v (loopOf kd) J))[p]? = some (false, q, c) ∧ p < cnt (W.st v) (turnEnd (loopOf kd)) J := by
    have good : ∀ {J}, (false, q, c) ∈ W.tickets v (loopOf kd) J → ∃ p, ∃ h : p < (goods (blksOf k C (loopOf kd)) (W.tickets v (loopOf kd) J)).length, (goods (blksOf k C (loopOf kd)) (W.tickets v (loopOf kd) J))[p] = (false, q, c) := fun h =>
      List.mem_iff_getElem.1 (List.mem_filter.2 ⟨h, decide_eq_true hl⟩)
    have wait : ∀ {J}, J < (W.runs v).length → W.Past v J → (false, q, c) ∈ W.tickets v (loopOf kd) J → (W.pc v J ∈ schedWaits ∨ 3215 ≤ W.pc v J ∧ W.pc v J < 3245) →
        ∃ J ≤ (W.runs v).length, W.Past v J ∧ ∃ p, (goods (blksOf k C (loopOf kd)) (W.tickets v (loopOf kd) J))[p]? = some (false, q, c) ∧ p < cnt (W.st v) (turnEnd (loopOf kd)) J := fun {J} a b h c => by
      obtain ⟨p, p1, p2⟩ := good h
      refine ⟨J, a.le, b, p, by rw [List.getElem?_eq_getElem p1, p2], ?_⟩
      obtain ⟨g0, g1, -⟩ := goods_wait T a b c
      rcases hk with rfl | rfl
      · exact lt_of_lt_of_eq p1 g1
      · exact lt_of_lt_of_eq p1 g0
    rcases sched_where S v7 v0 hs with ⟨h, -⟩ | ⟨h, -⟩ | h
    · exact wait hs.lt hs.past hin (h.imp_right fun h => by omega)
    · obtain ⟨p, p1, p2⟩ := good hin
      refine ⟨iv, hs.lt.le, hs.past, p, by rw [List.getElem?_eq_getElem p1, p2], ?_⟩
      rcases hk with rfl | rfl
      · obtain ⟨φ, x, a, l, -, -, -, -, h3, h4, -⟩ := holding (fitE T v) (fun y hy => began (fitE T v) y (by have := hs.lt; omega)) hs.lt.le hs.past (inn.2 (by omega))
        change p < cnt (W.st v) 3117 iv
        have p1 : p < (goods (expertBlks k C) (W.tickets v 1 iv)).length := p1
        have p2 : (goods (expertBlks k C) (W.tickets v 1 iv))[p] = (false, q, c) := p2
        have p3 : (l ++ [(true, x, a)])[p]? = some (false, q, c) := by rw [← h3, List.getElem?_eq_getElem p1, p2]
        rw [h3, List.length_append, List.length_singleton] at p1
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.1 p1) with h5 | h5
        · omega
        · rw [h5, List.getElem?_append_right le_rfl, Nat.sub_self] at p3; simp at p3
      · exact lt_of_lt_of_eq p1 (after0 hs.lt.le hs.past (by omega)).2
    · obtain ⟨J, j1, j2, -, -, j5⟩ := past_loops S v7 v0 hs h
      exact wait (j1.trans hs.lt) (hs.past.mono j1.le) (by rw [← j5 _ hm3]; exact hin) (.inr (by omega))
  obtain ⟨n, -, h⟩ := good_told T v7 v0 hJ hpJ hm3 hp2
  refine ⟨v, n, v7, v0, fun c' hc' => ?_⟩
  obtain ⟨kd', b, s, x, a, e1, e2, e3, e4, rfl, rfl⟩ := h c' hc'
  rw [hp1] at e4
  simp only [Option.some.injEq, Prod.mk.injEq] at e4
  obtain ⟨f1, rfl, rfl⟩ := e4
  obtain rfl := kind_two hk4 (job_is T e2 e3).kinds e1.symm (h2f.trans f1)
  rw [← f1] at e2
  exact e2

/-- **When a second product of a tile has been told all first ones of it are drawn.** -/
theorem firsts_drawn (S : W.Stuck) {c n b s : Nat} (h : W.Tasked c n 2 b s) : b < expertBlks k C ∧ ∀ q < 2, 12 * b + 12 ≤ (W.drawsOf 1 false q).card := by
  have T : Sums W := S.tot.toSums
  obtain ⟨u, iu, T0, h1, h2⟩ := task_at T h (by decide)
  obtain ⟨j, j1, j2, -, j4, l, s2, j5, -⟩ := told_gate T h1
  obtain ⟨l', j6, -⟩ := h2.got
  have hb : b = W.ρ u j 139938 := by
    obtain ⟨-, e⟩ := List.append_inj' (j6.symm.trans j5) rfl
    simp at e; exact e.1
  have hB : b < expertBlks k C := by rcases h2.is_ with ⟨h, -⟩ | ⟨-, h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ <;> first | exact h | cases h
  refine ⟨hB, fun q hq => ?_⟩
  rw [hb]
  exact two_polls S.uses T S.opened j2 (j1.trans h1.1) (h1.2.1.mono j1) j4 q hq

/-- **All first products of the shared expert's on a side are drawn, or a scheduler of that side waits in the first loop.** -/
theorem shared_out (S : W.Stuck) {q : Nat} (hq : q < 2) : 12 * sharedBlks k ≤ (W.drawsOf 0 false q).card ∨ ∃ (v : Thread k) (iv : Nat), W.Rests v iv ∧ wp v = 7 ∧ rk v = 0 ∧ W.pc v iv = 1137 := by
  have T : Sums W := S.tot.toSums
  obtain ⟨t, hc, hw, -⟩ := W.thread (2 * q) 7 0 (by omega) (by decide) (by decide)
  obtain ⟨v, iv, hmv, hs⟩ := some_stands S.toStopped t
  have v7 : wp v = 7 := hmv.2 ▸ hw
  have hvc : v.1.val = 2 * q := hmv.1 ▸ hc
  have v0 : rk v = 0 := by unfold rk; omega
  have hh : home v = q := by unfold home; omega
  have out : ∀ {J}, J ≤ (W.runs v).length → W.Past v J → 2626 ≤ W.pc v J ∧ W.pc v J < 3245 → 12 * sharedBlks k ≤ (W.drawsOf 0 false q).card := fun a b c => by
    obtain ⟨x, x1, x2⟩ := (after0 a b c).1.done
    rw [hh] at x2
    have x1 : 12 * sharedBlks k ≤ x := x1
    have := heard_below S.uses T S.opened a b x2; omega
  rcases sched_where S v7 v0 hs with ⟨h, hr⟩ | ⟨h, -⟩ | h
  · by_cases h1 : W.pc v iv = 1137
    · exact .inr ⟨v, iv, hr, v7, v0, h1⟩
    · refine .inl (out hs.lt.le hs.past ?_)
      rcases h with h | h
      · simp only [schedWaits, List.mem_cons, List.not_mem_nil, or_false] at h; omega
      · omega
  · exact .inl (out hs.lt.le hs.past (by omega))
  · obtain ⟨J, j1, j2, -⟩ := past_loops S v7 v0 hs h
    exact .inl (out (j1.trans hs.lt).le (hs.past.mono j1.le) (by omega))
end World
end Lachesis.MegaMoeEightGpus
