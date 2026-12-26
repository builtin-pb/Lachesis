import Kernels.MegaMoe.Jobs8
import Proofs.Kit.Counter

/-! # No ticket is given twice -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World Iv

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C}

theorem sched0 : ∀ q < len, potOk (tab [(0, 248, 0), (1170, 1172, 0), (1184, 1188, 0), (1189, 1264, 0)]) [(1270, 1)] q = true := tab_ok (by decide +kernel)
theorem heads_loop : headOf 1270 = 1264 ∧ predT 1264 = [1263, 2699] ∧ (cutOf 1264).isSome ∧ headOf 2699 = 2692 ∧ predT 2692 = [2680, 2691] ∧ (cutOf 2692).isSome ∧ headOf 2680 = 2678 ∧ headOf 2691 = 2678 ∧ line 2678 = (some (1042, true), .bra 2700) ∧ look (bankAt 2678) 1042 = some (.var 138405) := by decide +kernel
theorem draw_once : ∀ p ∈ drawL, onceOk 1270 [p] (if p ≤ 1309 then [(1264, 1271), (p + 1, 1367), (2580, 2731), (5923, 5924)] else [(1264, 1271), (p + 1, 2731), (5923, 5924)]) = true := by decide +kernel
/-- How many low tickets a counter gives in 2^32. -/
theorem low_count {S : Nat} (hS : S ≤ 88) (s : Nat) : wd s * S ≤ 704 := by unfold wd; split <;> omega

theorem no_wrap {G X : Nat} (h1 : X ≤ 75776 * 4 * (G + 1)) (h2 : G ≤ 4 * (704 * (X / 2 ^ 32 + 1))) : X < 2 ^ 32 ∧ G ≤ 2816 := by omega

/-- The visit of a number. -/
theorem visit {st : Nat → State} {K m : Nat} : ∀ {j}, m < cnt st K j → ∃ r < j, (st r).pc = K ∧ cnt st K r = m
  | 0, h => by cases h
  | j + 1, h => by
    by_cases h1 : m < cnt st K j
    · obtain ⟨r, h2, h3⟩ := visit h1; exact ⟨r, by omega, h3⟩
    · simp only [cnt] at h
      by_cases h2 : (st j).pc = K
      · rw [ite_eq_left h2] at h; exact ⟨j, by omega, h2, by omega⟩
      · rw [ite_eq_right h2] at h; omega

namespace World
variable {N : Nat → Nat}
/-- **A round that the scheduler goes on from had a task**, and its warp drew the task's ticket. -/
theorem closed_round (TN : Lanes W N) {t : Thread k} {i m : Nat} (hi : i ≤ (W.runs t).length) (hp : W.Past t i) (h0 : 1 ≤ m) (h : m < cnt (W.st t) 1270 i) :
    ∃ J s g T, J < i ∧ W.pc t J = 2678 ∧ W.Past t J ∧ cnt (W.st t) 1270 J = m ∧ W.Won N t J s g T := by
  obtain ⟨r, r1, r2, r3⟩ := visit h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := heads_loop
  obtain ⟨a, a1, a2, a3, a4, a5, -⟩ := arrived W (show r ≤ _ by omega) (hp.mono r1.le) r2 (by decide) h1 (by decide) (by decide) (by decide)
  have hpr := came_from W a2 a4 (by decide) h3
  rw [h2] at hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr
  rcases hpr with hpr | hpr
  · exfalso
    have := (W.way t).pot sched0 a2.le ((W.way t).pc_lt a2) (a := 0) (by rw [show (W.st t a).pc = 1263 from hpr]; rfl)
    simp only [weigh, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at this
    have h11 := cnt_step hpr (by decide)
    omega
  obtain ⟨b, b1, b2, b3, b4, b5, -⟩ := arrived W a2.le (a3.mono (Nat.le_succ a)) hpr (by decide) h4 (by decide) (by decide) (by decide)
  have hpr2 := came_from W b2 b4 (by decide) h6
  rw [h5] at hpr2
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr2
  obtain ⟨p, p1, p2, p3⟩ : ∃ p, W.pc t b = p ∧ headOf p = 2678 ∧ p < len ∧ 2678 < p ∧ (List.range (p - 2678)).all (fun j => !Nat.beq (2678 + j) 1270) = true := by
    rcases hpr2 with h | h
    · exact ⟨_, h, h7, by decide, by decide, by decide⟩
    · exact ⟨_, h, h8, by decide, by decide, by decide⟩
  obtain ⟨p3, p4, p5⟩ := p3
  obtain ⟨c, c1, c2, c3, c4, c5, c6⟩ := arrived W b2.le (b3.mono (Nat.le_succ b)) p1 p3 p2 (by omega) (by decide) p5
  have hz : W.ρ t b 138405 = 0 := (W.way t).passed1 (q := 2678) (r := 1042) (u := 2700) (c := .var 138405) b2.le p1 p3 (by omega) (by omega) h9 h10 (by simp only [Term.avoids, Bool.or_eq_true, blt_dec, ble_dec, decide_eq_true_eq]; unfold ans; unfold len at p3; omega)
  rw [c6 _ (.inl (by decide))] at hz
  have hc : cnt (W.st t) 1270 (c + 1) = m := by rw [c5, cnt_step p1 (by omega), b5, cnt_step hpr (by decide), a5, r3]
  rcases out TN c2 c3 c4 with ⟨s, g, T, hW, -⟩ | ⟨⟨-, hL, -⟩, -⟩
  · exact ⟨c + 1, s, g, T, by omega, c4, c3, hc, hW⟩
  · rw [hL] at hz; cases hz

/-- A ticket below the tasks' number. -/
def Low (W : World k d C) (N : Nat → Nat) (e : W.E) : Prop := ∃ K p s v b w i x, (K, p, s, v, b) ∈ draws ∧ W.Tix w i p e x ∧ x % 2 ^ 32 < wd s * sumTo N 32

/-- A won round's ticket. -/
theorem won_tix {t : Thread k} {J s g T : Nat} (hJ : J ≤ (W.runs t).length) (hp : W.Past t J) (h : W.Won N t J s g T) : ∃ K p v b w i e x, (K, p, s, v, b) ∈ draws ∧ W.Tix w i p e x ∧ w.1 = t.1 ∧ wp w = wp t ∧ cnt (W.st w) 1270 i = cnt (W.st t) 1270 J ∧ x % 2 ^ 32 = T := by
  obtain ⟨⟨K, p, s', v, b0⟩, hx, hs⟩ := shuf_draw s h.1
  change s' = s at hs
  subst hs
  obtain ⟨g1, g2, g3, g4⟩ := h.2.1
  obtain ⟨w, i0, e, x, a1, a2, a3, a4, a5, -, -⟩ := heard_draw hx (g1.trans_le hJ) (hp.mono g1) g2
  exact ⟨K, p, v, b0, w, i0, e, x, hx, a1, a2, a3, by rw [a4, g3], by rw [← a5, g4]⟩

theorem same_tix {t u : Thread k} {i j p q x y : Nat} {e : W.E} (h : W.Tix t i p e x) (h' : W.Tix u j q e y) : t = u ∧ i = j ∧ p = q ∧ x = y := by
  have h1 := h.ev.symm.trans h'.ev
  injection h1 with a b
  subst a
  obtain rfl := (Prod.mk.inj b).2
  obtain rfl : p = q := h.pc.symm.trans h'.pc
  exact ⟨rfl, rfl, rfl, (tix_inj h h').2⟩

open Classical in
/-- How many additions are before one. -/
noncomputable def rank (W : World k d C) (o : Nat) (e : W.E) : Nat := ((W.drawn o).filter (W.H.co · e)).card

/-- **A ticket's number is that of the additions before it**, but for whole turns of the counter. -/
theorem tix_rank {t : Thread k} {i p x : Nat} {e : W.E} (X : W.Tix t i p e x) : x % 2 ^ 32 = W.rank (ctr t.1 p) e % 2 ^ 32 := by
  classical
  have ho := ctr_in (c := t.1) (p := p)
  have hC := counted (W := W) ho
  have ho' := ctr_low (c := t.1) (p := p)
  generalize hoo : ctr t.1 p = o at *
  have rvx : ∀ {t : Thread k} {i p x : Nat} {e : W.E}, W.Tix t i p e x → W.H.rv e = .num x := fun X => by simp [Exec.rv, Exec.acc?, X.ev, Op.rv?, Op.mapR]
  have key := hC.count W.ha (P := fun S v => ∃ n, v = .num n ∧ n % 2 ^ 32 = S.card % 2 ^ 32) ?_ ?_ e (mem_drawn.2 ⟨t, i, p, x, X, hoo⟩)
  · obtain ⟨n, h1, h2⟩ := key
    rw [rvx X] at h1; cases h1
    unfold rank; convert h2
  · intro a ha h0
    obtain ⟨v, i', p', x', X', hc⟩ := mem_drawn.1 ha
    refine ⟨x', rvx X', ?_⟩
    have hfp : W.H.fp a = gl k (bufA k + o) 4 := by simp only [Exec.fp, X'.ev, Ev.fp, hc]
    have hR : W.H.Reads a := (hC.rmw a ha).1
    have z : ∀ i < 4, x' / 256 ^ i % 256 = 0 := fun i hi => by
      obtain ⟨e0, l, hrf, hal, h1 | ⟨t', j2, j', x, rc, g1, -⟩⟩ := byte_from W (v := bufA k + o) (w := 4) hfp hR (rvx X') (by omega) (by omega) hi
      · have hz := KLaunch.Holds.init W.set.admits (W.set.host.words.2 (o + i) (by omega) (by omega)) (j := 0) (l := l) (by decide) (by
          rw [show inBuffer k (o + i) + 0 = bufA k + o + i by unfold inBuffer; change bufA k + _ + 0 = _; omega]; exact hal)
        rw [h1.2 _ hz]; simp
      · exact absurd (h0 _ _ hrf) (not_init_own g1)
    rw [Finset.card_empty]
    exact zero_word (z 0 (by decide)) (z 1 (by decide)) (z 2 (by decide)) (z 3 (by decide))
  · rintro a ha ⟨n, h1, h2⟩
    obtain ⟨v, i', p', x', X', hc⟩ := mem_drawn.1 ha
    rw [rvx X'] at h1; cases h1
    have hn : a ∉ (W.drawn o).filter (W.H.co · a) := fun h => W.ha.wf.co_irrefl a (Finset.mem_filter.1 h).2
    refine ⟨(n % 2 ^ 32 + 1) % 2 ^ 32, ?_, ?_⟩
    · simp only [Exec.wv, X'.ev, Exec.acc?, Op.mapR, Upd.eval, AtomOp.apply, op_add]; simp
    · rw [Finset.card_insert_of_notMem hn]; omega

theorem rank_inj {o : Nat} (ho : o ∈ ctrL) {a b : W.E} (ha : a ∈ W.drawn o) (hb : b ∈ W.drawn o) (h : W.rank o a = W.rank o b) : a = b := by
  classical
  exact (counted ho).card_inj W.ha ha hb (by unfold rank at h; convert h)
theorem rank_lt {o : Nat} {a : W.E} (ha : a ∈ W.drawn o) : W.rank o a < (W.drawn o).card := by
  classical
  have := CountedFp.card_lt W.ha ha
  unfold rank; convert this

/-- One draw a line and round. -/
theorem draw_one {t : Thread k} {i j p x y : Nat} {e f : W.E} (h : W.Tix t i p e x) (h' : W.Tix t j p f y) (hc : cnt (W.st t) 1270 i = cnt (W.st t) 1270 j) : e = f ∧ i = j := by
  have : i = j := (W.way t).once_eq (draw_once p h.low) h.lt h'.lt (by rw [show (W.st t i).pc = p from h.pc]; simp) (by rw [show (W.st t j).pc = p from h'.pc]; simp) hc
  subst this
  exact ⟨(tix_inj h h').1, rfl⟩

theorem first_round {t : Thread k} {i p x : Nat} {e : W.E} (h : W.Tix t i p e x) : 1 ≤ cnt (W.st t) 1270 i := by
  have := (W.way t).dom (H := 1270) (l := [(1271, 1367), (2580, 2700)]) (by decide +kernel) h.lt.le (by rw [show (W.st t i).pc = p from h.pc]; have := h.low; simp only [drawL, List.mem_cons, List.not_mem_nil, or_false] at this; rcases this with rfl | rfl | rfl | rfl <;> decide) ((W.way t).pc_lt h.lt)
  omega

/-- **The counters do not wrap**: each draw of a lane but its last was in a round that had a task, and few numbers below 2^32 are of tasks. -/
theorem few_draws (TN : Lanes W N) : ∃ G : Finset W.E, (∀ e, e ∈ G ↔ W.Low N e) ∧ G.card ≤ 2816 ∧ ∀ o ∈ ctrL, (W.drawn o).card < 2 ^ 32 := by
  classical
  let A : Finset W.E := W.drawn 28 ∪ W.drawn 32 ∪ W.drawn 36 ∪ W.drawn 40
  have hA : ∀ {e}, e ∈ A ↔ ∃ v i p x, W.Tix v i p e x := fun {e} => by
    simp only [A, Finset.mem_union, mem_drawn]
    constructor
    · rintro (((h | h) | h) | h) <;> (obtain ⟨v, i, p, x, X, -⟩ := h; exact ⟨v, i, p, x, X⟩)
    · rintro ⟨v, i, p, x, X⟩
      rcases ctr_mem (c := v.1) (p := p) with h | h | h | h
      exacts [.inl (.inl (.inl ⟨v, i, p, x, X, h⟩)), .inl (.inl (.inr ⟨v, i, p, x, X, h⟩)), .inl (.inr ⟨v, i, p, x, X, h⟩), .inr ⟨v, i, p, x, X, h⟩]
  let G := A.filter (W.Low N)
  have hG : ∀ e, e ∈ G ↔ W.Low N e := fun e => by
    simp only [G, Finset.mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨by obtain ⟨_, _, _, _, _, w, i, x, -, X, -⟩ := h; exact hA.2 ⟨_, _, _, _, X⟩, h⟩⟩
  have sub : ∀ o ∈ ctrL, W.drawn o ⊆ A := fun o ho e he => by
    obtain ⟨v, i, p, x, X, -⟩ := mem_drawn.1 he; exact hA.2 ⟨v, i, p, x, X⟩
  -- each lane's draws at a line, but its last, by their rounds' tickets
  have h1 : A.card ≤ 75776 * 4 * (G.card + 1) := by
    let R : W.E → (Thread k × Fin 4) × Option W.E → Prop := fun e b => ∃ v i p x, W.Tix v i p e x ∧ b.1.1 = v ∧ drawL[b.1.2.val]? = some p ∧
      ((∃ f w j q y, b.2 = some f ∧ W.Tix w j q f y ∧ cnt (W.st w) 1270 j = cnt (W.st v) 1270 i) ∨ b.2 = none ∧ ∀ i2 p2 e2 x2, W.Tix v i2 p2 e2 x2 → cnt (W.st v) 1270 i2 ≤ cnt (W.st v) 1270 i)
    have h2 : (Finset.univ ×ˢ (insert none (G.image some)) : Finset ((Thread k × Fin 4) × Option W.E)).card ≤ 75776 * 4 * (G.card + 1) := by
      rw [Finset.card_product, Finset.card_univ]
      refine Nat.mul_le_mul ?_ ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ Finset.card_image_le))
      rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin, W.set.nctas, W.set.nthreads]
    refine (Finset.card_le_card_of_forall_subsingleton R (fun e he => ?_) fun b hb e he f hf => ?_).trans h2
    · obtain ⟨v, i, p, x, X⟩ := hA.1 he
      obtain ⟨n, hn⟩ := List.mem_iff_getElem?.1 X.low
      have hn4 : n < 4 := (List.getElem?_eq_some_iff.1 hn).1
      by_cases hl : ∀ i2 p2 e2 x2, W.Tix v i2 p2 e2 x2 → cnt (W.st v) 1270 i2 ≤ cnt (W.st v) 1270 i
      · exact ⟨((v, ⟨n, hn4⟩), none), by simp, v, i, p, x, X, rfl, hn, .inr ⟨rfl, hl⟩⟩
      · simp only [not_forall, Nat.not_le] at hl
        obtain ⟨i2, p2, e2, x2, X2, hlt⟩ := hl
        obtain ⟨J, s, g, T, j1, j2, j3, j4, hW⟩ := closed_round TN X2.lt.le X2.past (first_round X) hlt
        obtain ⟨K, q, vv, b, w, j, f, y, hx, Y, -, -, y1, y2⟩ := won_tix (j1.le.trans X2.lt.le) j3 hW
        refine ⟨((v, ⟨n, hn4⟩), some f), ?_, v, i, p, x, X, rfl, hn, .inl ⟨f, w, j, q, y, rfl, Y, y1.trans j4⟩⟩
        simp only [Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_image, reduceCtorEq, false_or, Option.some.injEq, exists_eq_right]
        exact (hG f).2 ⟨K, q, s, vv, b, w, j, y, hx, Y, by rw [y2]; exact hW.2.2.1⟩
    · obtain ⟨-, v, i, p, x, X, rfl, hp, hr⟩ := he
      obtain ⟨-, v', i', p', x', X', hv, hp', hr'⟩ := hf
      subst hv
      rw [hp] at hp'; cases hp'
      refine (draw_one X X' ?_).1
      rcases hr with ⟨a, w, j, q, y, a1, Y, a2⟩ | ⟨a1, a2⟩ <;> rcases hr' with ⟨a', w', j', q', y', a1', Y', a2'⟩ | ⟨a1', a2'⟩
      · rw [a1] at a1'; cases a1'
        obtain ⟨rfl, rfl, -, -⟩ := same_tix Y Y'
        rw [← a2, a2']
      · rw [a1] at a1'; cases a1'
      · rw [a1] at a1'; cases a1'
      · exact le_antisymm (a2' _ _ _ _ X) (a2 _ _ _ _ X')
  -- and few tickets are low
  have hB := sum_blk TN.small
  have h3 : ∀ o ∈ ctrL, (G.filter (· ∈ W.drawn o)).card ≤ 704 * (A.card / 2 ^ 32 + 1) := fun o ho => by
    have h4 : (Finset.range 704 ×ˢ Finset.range (A.card / 2 ^ 32 + 1)).card = 704 * (A.card / 2 ^ 32 + 1) := by simp
    rw [← h4]
    refine Finset.card_le_card_of_injOn (fun e => (W.rank o e % 2 ^ 32, W.rank o e / 2 ^ 32)) (fun e he => ?_) fun a ha b hb hab => ?_
    · obtain ⟨he1, he2⟩ := Finset.mem_filter.1 he
      obtain ⟨K, p, s, vv, b, w, j, y, hx, Y, hy⟩ := (hG e).1 he1
      obtain ⟨v, i, p', x, X, hc⟩ := mem_drawn.1 he2
      obtain ⟨rfl, rfl, rfl, rfl⟩ := same_tix Y X
      have h5 := tix_rank Y
      rw [hc] at h5
      have h6 := rank_lt he2
      have h7 := Finset.card_le_card (sub o ho)
      have h8 := low_count hB s
      simp only [Finset.coe_product, Set.mem_prod, Finset.coe_range, Set.mem_Iio]
      exact ⟨by omega, Nat.lt_succ_of_le (Nat.div_le_div_right (by omega))⟩
    · obtain ⟨-, ha2⟩ := Finset.mem_filter.1 ha
      obtain ⟨-, hb2⟩ := Finset.mem_filter.1 hb
      simp only [Prod.mk.injEq] at hab
      exact rank_inj ho ha2 hb2 (by omega)
  have h4 : G.card ≤ 4 * (704 * (A.card / 2 ^ 32 + 1)) := by
    have h5 : G ⊆ (G.filter (· ∈ W.drawn 28)) ∪ (G.filter (· ∈ W.drawn 32)) ∪ (G.filter (· ∈ W.drawn 36)) ∪ (G.filter (· ∈ W.drawn 40)) := fun e he => by
      have := (Finset.mem_filter.1 he).1
      simp only [A, Finset.mem_union] at this
      simp only [Finset.mem_union, Finset.mem_filter, he, true_and]; exact this
    have h6 := Finset.card_le_card h5
    have a1 := Finset.card_union_le (G.filter (· ∈ W.drawn 28) ∪ G.filter (· ∈ W.drawn 32) ∪ G.filter (· ∈ W.drawn 36)) (G.filter (· ∈ W.drawn 40))
    have a2 := Finset.card_union_le (G.filter (· ∈ W.drawn 28) ∪ G.filter (· ∈ W.drawn 32)) (G.filter (· ∈ W.drawn 36))
    have a3 := Finset.card_union_le (G.filter (· ∈ W.drawn 28)) (G.filter (· ∈ W.drawn 32))
    have b1 := h3 28 (by decide)
    have b2 := h3 32 (by decide)
    have b3 := h3 36 (by decide)
    have b4 := h3 40 (by decide)
    omega
  obtain ⟨h5, h6⟩ := no_wrap h1 h4
  exact ⟨G, hG, h6, fun o ho => (Finset.card_le_card (sub o ho)).trans_lt h5⟩

/-- **A ticket's number is that of the additions before it.** -/
theorem tix_num (TN : Lanes W N) {t : Thread k} {i p x : Nat} {e : W.E} (X : W.Tix t i p e x) : x % 2 ^ 32 = W.rank (ctr t.1 p) e := by
  obtain ⟨-, -, -, h⟩ := few_draws TN
  rw [tix_rank X, Nat.mod_eq_of_lt ((rank_lt (mem_drawn.2 ⟨_, _, _, _, X, rfl⟩)).trans (h _ ctr_in))]

/-- **No ticket is given twice.** -/
theorem tix_once (TN : Lanes W N) {t u : Thread k} {i j p q x y : Nat} {e f : W.E} (X : W.Tix t i p e x) (Y : W.Tix u j q f y) (hc : ctr t.1 p = ctr u.1 q) (h : x % 2 ^ 32 = y % 2 ^ 32) : t = u ∧ i = j ∧ p = q := by
  have h1 := tix_num TN X
  have h2 := tix_num TN Y
  rw [← hc] at h2
  have := rank_inj ctr_in (mem_drawn.2 ⟨_, _, _, _, X, rfl⟩) (mem_drawn.2 ⟨_, _, _, _, Y, hc.symm⟩) (by omega)
  subst this
  obtain ⟨a, b, c, -⟩ := same_tix X Y
  exact ⟨a, b, c⟩
end World
end Lachesis.MegaMoe
#print axioms Lachesis.MegaMoe.World.tix_once
