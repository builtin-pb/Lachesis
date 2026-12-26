import Kernels.MegaMoeEightGpus.Jobs6
import Kernels.MegaMoeEightGpus.EpiE

/-!
# Each ticket heard is a draw

All draws of a warp are one lane's, the elected one's. What any lane hears at a shuffle is that lane's draw of the line before. -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World Arith Look Epi

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C}

namespace World
/-- The lane that its warp elects. -/
def First (t : Thread k) : Prop := ∃ q, (env k t).elected full = some q ∧ q.val = ln t
theorem first_chosen {t : Thread k} (h : First t) : chosen t = ln t := by obtain ⟨q, h1, h2⟩ := h; unfold chosen; rw [h1]; exact h2
theorem chosen_first (W : World k C) {t : Thread k} (h : chosen t = ln t) : First t := by obtain ⟨q, h1, h2⟩ := chosen_eq W.set t; exact ⟨q, h1, h2 ▸ h⟩
theorem first_one (W : World k C) {t u : Thread k} (hm : Mate t u) (h : First t) (h' : First u) : t = u := by
  have h1 := chosen_same W hm
  rw [first_chosen h, first_chosen h'] at h1
  exact Prod.ext hm.1 (Fin.ext (by have := hm.2; unfold wp at this; unfold ln at h1; omega))

variable {d : Pull_}
/-- Whoever draws is the elected lane. -/
theorem pull_first (hd : d ∈ pulls) {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hpc : W.pc t i = d.p) : First t := by
  obtain ⟨-, -, -, -, -, -, h⟩ := World.sole hi hpc (W.clean hp) (draw_text hd).sole
  exact h
/-- Behind the election each lane knows the elected one. -/
theorem elect_known (hd : d ∈ pulls) {t : Thread k} {i : Nat} (hi : i ≤ (W.runs t).length) (hp : W.Past t i) (hpc : W.pc t i = d.p + 1) : W.ρ t i (ans d.K 0) = chosen t := by
  have T := W.way t
  have X := draw_text hd
  obtain ⟨o1, o2, o3, o4, o5, o6, o7⟩ := X.ord
  obtain ⟨x, c, a, m, t0, l1, l2, l3, l4, l5⟩ := sole_lines X.sole
  obtain ⟨j, j1, j2, j3⟩ := T.since_dom X.dom hi (by rw [show (W.st t i).pc = _ from hpc]; exact inn.2 ⟨by omega, by omega⟩) (by rw [show (W.st t i).pc = _ from hpc]; exact o6)
  have j2 : W.pc t j = d.K := j2
  have hj : j < (W.runs t).length := by omega
  have hl : line (W.pc t j) = _ := (congrArg line j2).trans l1
  have hf := W.clean hp j1 (List.getElem?_eq_getElem hj) (by rw [hl]; rfl)
  obtain ⟨h1, -⟩ := elect_both (List.getElem?_eq_getElem hj) hf hl l3
  have g := T.gave hj (k := 0) (r := x) (by rw [show line (W.st t j).pc = _ from hl]; rfl) (by decide)
  rw [show (W.st t j).pc = d.K from j2, h1] at g
  rw [← show W.ρ t (j + 1) (ans d.K 0) = chosen t from g]
  exact T.hold_ans (K := d.K) (k := 0) (i := j + 1) (j := i) (by decide) (by unfold len; unfold tlen at o6; omega) j1 hi fun q h7 h8 h9 => by
    have := j3 q (by omega) (by omega)
    rw [h9] at this; have := inn.1 this; omega

/-- **What a lane hears of a draw**: the number that the elected lane has read, at the line before the same shuffle. -/
theorem heard_draw (U : W.X.Each Uses) (O : Opened W) (hd : d ∈ pulls) {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t (i + 1)) (hpc : W.pc t i = d.p + 1) :
    ∃ (w : Thread k) (j : Nat) (e : W.E), Mate w t ∧ First w ∧ j + 1 < (W.runs w).length ∧ W.Past w (j + 1) ∧ (W.st w (j + 1)).meets = (W.st t i).meets ∧ W.pc w j = d.p ∧ W.pc w (j + 1) = d.p + 1 ∧
      W.H.ev e = .own w (w, j) 0 (addOne k (ctrOf d.m d.two (d.side (home w))) (.num (W.rank_ d.m d.two (d.side (home w)) e % 2 ^ 32))) ∧ W.ρ t (i + 1) (ans (d.p + 1) 0) = W.rank_ d.m d.two (d.side (home w)) e % 2 ^ 32 := by
  have X := draw_text hd
  obtain ⟨o1, o2, o3, o4, o5, o6, o7⟩ := X.ord
  obtain ⟨x, y, a, e, m, ta, te, l1, l2, l3, l4, l5, l6⟩ := X.hear
  have hpi := hp.mono (Nat.le_succ i)
  have hK := elect_known hd hi.le hpi hpc
  have hc := chosen_lt W.set t
  obtain ⟨n, ⟨w, i', c1, c2, c3, c4, c5, c6, c7, c8⟩, g5⟩ := shfl_idx hi hpi (hp i (Nat.lt_succ_self i)) (by rw [hpc]; exact l1) l2 (by rw [hpc]; exact l3) (by rw [hpc]; exact l4) (by rw [l6, hK]; exact hc)
  rw [l6, hK] at c3
  have hm : Mate w t := ⟨c1, c2⟩
  have hw : First w := chosen_first W (by rw [chosen_same W hm]; exact c3.symm)
  have hpw : W.pc w i' = d.p + 1 := c7.trans hpc
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (not_first W (t := w) (i := i') (by rw [hpw]; omega))
  have hj : j < (W.runs w).length := by have : j + 1 < _ := c4; omega
  have hpr := came_from W hj hpw o6 (by omega) X.preds.2.1
  rw [X.preds.1] at hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr
  have hpj : W.Past w j := c5.mono (Nat.le_succ j)
  have hjp : W.pc w j = d.p := by
    refine hpr.resolve_left fun h => ?_
    obtain ⟨r, r1, r2⟩ := brOk_is X.past
    have h1 := (took_br hj h r1 r2).1 (by rw [hpw]; omega)
    simp only [Term.eval, op_eq] at h1
    have h1 := ite10 h1
    obtain ⟨x', c, a', m', t0, k1, k2, k3, k4, k5⟩ := sole_lines X.sole
    have hl : d.b < len := by unfold len; unfold tlen at o6; omega
    obtain ⟨f1, f2, f3, f4⟩ := (W.way w).at_ (q := d.K) hj.le h hl (by omega) (by omega)
    obtain ⟨l, -, ⟨q, q1, q2⟩, -, f6⟩ := mark (j := j - (d.b - d.K)) (by omega) f2 f4 (W.clean (hpj.mono (by omega))) k1 k2 k3 k4 k5
    obtain ⟨-, -, b3⟩ := ans_back W hj.le h hl (s := d.K + 1) (by omega) (by omega)
    rw [show j - (d.b - (d.K + 1)) + 1 = j - (d.b - d.K) + 1 + 1 by omega, f6] at b3
    obtain ⟨q', q3, q4⟩ := hw
    rw [q1] at q3
    have : l = ln w := by rw [← q2, Option.some.inj q3, q4]
    rw [b3, ite_eq_left this] at h1; cases h1
  -- the draw's event
  obtain ⟨u, pk, r1, r2⟩ := pull_rec hd hj hpj hjp
  obtain ⟨e0, he⟩ := c5 j (Nat.lt_succ_self j) ((own_of (runs := W.X.all) (List.getElem?_eq_getElem hj)).2 (by rw [r1]; rfl) : ownAt W.X.all w j 0 0 = some (addOne k (ctrOf d.m d.two (d.side (home w))) u))
  have hA := draw_ev hd he hjp
  have hR := draw_reads U O (pulls_low d hd).1 (side_lt d w) ⟨d, hd, rfl, rfl⟩ hA
  have hu : u = .num (W.rank_ d.m d.two (d.side (home w)) e0 % 2 ^ 32) := by simpa [Exec.rv, Exec.acc?, he, Op.rv?, Op.mapR] using hR
  refine ⟨w, j, e0, hm, hw, c4, c5, c6, hjp, hpw, by rw [he, hu], ?_⟩
  have g := (W.way t).gave hi (k := 0) (r := x) (by rw [show (W.st t i).pc = _ from hpc, l1]; rfl) (by decide)
  rw [show (W.st t i).pc = d.p + 1 from hpc, g5, Option.getD_some, c8, l5] at g
  rw [g]
  have e1 : W.ρ w (j + 1) d.v = W.ρ w (j + 1) (ans d.p 0) := by
    have hl : d.p < len := by unfold len; unfold tlen at o6; omega
    rw [(W.way w).enters' hj hjp hpw rfl X.preds.2.2, ans_is W hj (by unfold ans; unfold len at hl; omega) (by rw [hjp]; exact ⟨le_rfl, by unfold ans; omega⟩), hjp, Nat.sub_self]
    simp only [Term.eval, bump]
    rw [ite_eq_left ⟨le_rfl, by unfold ans; omega⟩, Nat.sub_self]
  rw [show W.ρ w j.succ d.v = _ from e1, r2, hu]
  change _ % 2 ^ 32 % 2 ^ (8 * 4) % 2 ^ 32 = _
  omega
end World
end Lachesis.MegaMoeEightGpus
