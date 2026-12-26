import Kernels.MegaMoe.TaskD
import Kernels.MegaMoe.JobsG
import Kernels.MegaMoe.Gate

/-! # What a scheduler's lane that has stopped has told

In a run that has stopped for good, a mate of a lane that has told a round's letter has come to that round's end too: the meetings before it are over, and a gate that one lane has passed stands open for all. -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World Iv

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C}

theorem ends_tab : ∀ q < len, potOk (tab [(0, 248, 0), (1170, 1172, 0), (1184, 1188, 0), (1189, 1271, 0), (1271, 1367, 1), (2580, 2679, 1), (2679, 2731, 0)]) [(1270, 1), (2678, -1)] q = true := tab_ok (by decide +kernel)
theorem ends_flat : flatOn 2679 1 = true ∧ flatOn 2681 8 = true ∧ flatOn 2700 1 = true ∧ flatOn 2702 9 = true ∧ line 2701 = (some (2079, true), .bra 2714) ∧ look (bankAt 2701) 2079 = some (.binary (.setp .gt 32 false) (.unary .mov (.var 2)) (.lit 1)) := by decide +kernel
theorem ends_wait : ((List.range len).all fun p => !(waitK (line p).2 || (line p).2.mask.isSome) || !(Nat.ble 2679 p && Nat.blt p 2692 || Nat.ble 2700 p && Nat.blt p 2712)) = true ∧ shufL.all (fun s => !waitK (line s).2) = true := by decide +kernel
theorem ends_dom : domOk 2678 [(2679, 2727)] = true ∧ predR 14 5923 = [2730] ∧ headOf 2730 = 2727 ∧ (∀ s ∈ shufL, together s = true) := by decide +kernel
theorem sched_waits : ((List.range len).all fun p => !(waitK (line p).2 && (roleAt p).testBit 14) || [119, 241, 1199, 1270, 2674, 2677, 2725, 2729].any (Nat.beq p)) = true := by decide +kernel

namespace World
variable {N : Nat → Nat}

/-- A visit to a round's end. -/
theorem end_visit {t : Thread k} {F n : Nat} (hF : F ≤ (W.runs t).length) (hp : W.Past t F) (h : n < cnt (W.st t) 2678 F) : ∃ J < F, W.pc t J = 2678 ∧ W.Past t J ∧ cnt (W.st t) 1270 J = n + 1 := by
  obtain ⟨J, h1, h2, h3⟩ := (W.way t).nth h
  have h4 := (W.way t).pot ends_tab (show J ≤ _ by omega) ((W.way t).pc_lt (by omega)) (a := 1) (by rw [h2]; rfl)
  simp only [weigh, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h4
  exact ⟨J, h1, h2, hp.mono h1.le, by omega⟩
theorem visit_end {t : Thread k} {F J n : Nat} (hJ : J < F) (hF : F ≤ (W.runs t).length) (h2 : W.pc t J = 2678) (hc : cnt (W.st t) 1270 J = n + 1) : n < cnt (W.st t) 2678 F := by
  have h4 := (W.way t).pot ends_tab (show J ≤ _ by omega) ((W.way t).pc_lt (by omega)) (a := 1) (by rw [show (W.st t J).pc = 2678 from h2]; rfl)
  simp only [weigh, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h4
  have h5 := (W.way t).cnt_mono (K := 2678) (show J + 1 ≤ F by omega)
  simp only [cnt] at h5; rw [ite_eq_left (show (W.st t J).pc = 2678 from h2)] at h5; omega

/-- **From a round's end lanes 0 and 1 go on to tell its letter.** -/
theorem goes_post (TN : Lanes W N) {t : Thread k} (hw : wp t = 7) (h0 : rk t = 0) (hl : ln t < 2) {J F n : Nat} (hJ : J < F) (hF : F ≤ (W.runs t).length) (hp : W.Past t F) (hpc : W.pc t J = 2678) (hc : cnt (W.st t) 1270 J = n + 1)
    (hend : ¬(2679 ≤ W.pc t F ∧ W.pc t F < 2692 ∨ 2700 ≤ W.pc t F ∧ W.pc t F < 2712)) : ∃ iu < F, (W.pc t iu = 2689 ∨ W.pc t iu = 2711) ∧ cnt (W.st t) 1270 iu = n + 1 ∧ ∃ y, Told8 W (t.1 + ln t) n 0 y t iu := by
  have T := W.way t
  obtain ⟨f1, f2, f3, f4, l3, l4⟩ := ends_flat
  obtain ⟨-, l1, l2, -⟩ := line2692
  obtain ⟨-, -, -, -, -, -, -, -, h9, h10⟩ := heads_loop
  have hJl : J < (W.runs t).length := by omega
  have hld : ld t.1 = t.1.val := by unfold ld; unfold rk at h0; omega
  have gt0 : ∀ {j}, j ≤ (W.runs t).length → (Term.binary (.setp .gt 32 false) (.unary .mov (.var 2)) (.lit 1)).eval (W.ρ t j) = 0 := fun {j} hj => by
    simp only [Term.eval, op_mov, op_gt, ln_num hj]; exact ite_eq_right (by omega)
  have same : ∀ {iu}, J ≤ iu → iu ≤ (W.runs t).length → (∀ m, J ≤ m → m < iu → W.pc t m ≠ 1270) → cnt (W.st t) 1270 iu = n + 1 := fun {iu} h1 h2 h3 => by rw [cnt_same h1 h3, hc]
  by_cases h1 : W.pc t (J + 1) = 2679
  · have hJ1 : J + 1 < F := by
      rcases Nat.lt_or_eq_of_le (show J + 1 ≤ F from hJ) with h | h
      · exact h
      · rw [h] at h1; omega
    obtain ⟨g1, g2⟩ := ahead (J := F) hF f1 h1 hJ1.le fun q hq => by omega
    have g3 : W.pc t (J + 1 + 1 + 1) = 2681 := by
      by_contra hne
      exact (took_br (show J + 1 + 1 < (W.runs t).length by rcases Nat.lt_or_eq_of_le g1 with h | h <;> [omega; (rw [h] at g2; omega)]) g2 l1 l2).1 hne (gt0 (by omega))
    have g4 : J + 1 + 1 < F := by
      rcases Nat.lt_or_eq_of_le g1 with h | h
      · exact h
      · rw [h] at g2; omega
    obtain ⟨g5, g6⟩ := ahead (J := F) hF f2 g3 g4 fun q hq => by omega
    have g7 : J + 1 + 1 + 1 + 8 < F := by
      rcases Nat.lt_or_eq_of_le g5 with h | h
      · exact h
      · rw [h] at g6; omega
    have hs := same (iu := J + 1 + 1 + 1 + 8) (by omega) (by omega) fun m m1 m2 => by
      by_cases a1 : m = J
      · rw [a1, hpc]; decide
      by_cases a2 : m = J + 1
      · rw [a2, h1]; decide
      by_cases a3 : m = J + 1 + 1
      · rw [a3, g2]; decide
      have := (ahead (J := F) hF (flat_le f2 (show m - (J + 1 + 1 + 1) ≤ 8 by omega)) g3 g4 fun q hq => by omega).2
      rw [show J + 1 + 1 + 1 + (m - (J + 1 + 1 + 1)) = m by omega] at this
      omega
    exact ⟨_, g7, .inl g6, hs, _, by omega, hp.mono g7.le, by rw [hld], by unfold ld at hld ⊢; omega, hw, hs, .inl ⟨g6, _, rfl, rfl⟩⟩
  · have h2 : W.pc t (J + 1) = 2700 := by
      by_contra hne
      have := (took_br hJl hpc h9 h10).2 hne
      exact (took_br hJl hpc h9 h10).1 h1 this
    have hJ1 : J + 1 < F := by
      rcases Nat.lt_or_eq_of_le (show J + 1 ≤ F from hJ) with h | h
      · exact h
      · rw [h] at h2; omega
    obtain ⟨g1, g2⟩ := ahead (J := F) hF f3 h2 hJ1.le fun q hq => by omega
    have g4 : J + 1 + 1 < F := by
      rcases Nat.lt_or_eq_of_le g1 with h | h
      · exact h
      · rw [h] at g2; omega
    have g3 : W.pc t (J + 1 + 1 + 1) = 2702 := by
      by_contra hne
      exact (took_br (show J + 1 + 1 < (W.runs t).length by omega) g2 l3 l4).1 hne (gt0 (by omega))
    obtain ⟨g5, g6⟩ := ahead (J := F) hF f4 g3 g4 fun q hq => by omega
    have g7 : J + 1 + 1 + 1 + 9 < F := by
      rcases Nat.lt_or_eq_of_le g5 with h | h
      · exact h
      · rw [h] at g6; omega
    have hs := same (iu := J + 1 + 1 + 1 + 9) (by omega) (by omega) fun m m1 m2 => by
      by_cases a1 : m = J
      · rw [a1, hpc]; decide
      by_cases a2 : m = J + 1
      · rw [a2, h2]; decide
      by_cases a3 : m = J + 1 + 1
      · rw [a3, g2]; decide
      have := (ahead (J := F) hF (flat_le f4 (show m - (J + 1 + 1 + 1) ≤ 9 by omega)) g3 g4 fun q hq => by omega).2
      rw [show J + 1 + 1 + 1 + (m - (J + 1 + 1 + 1)) = m by omega] at this
      omega
    exact ⟨_, g7, .inr g6, hs, _, by omega, hp.mono g7.le, by rw [hld], by unfold ld at hld ⊢; omega, hw, hs, .inr ⟨g6, rfl⟩⟩

/-- A lane that tells a letter has been at its round's end. -/
theorem told_end {c n x y : Nat} {u : Thread k} {iu : Nat} (h : Told8 W c n x y u iu) : ∃ J < iu, W.pc u J = 2678 ∧ W.Past u J ∧ cnt (W.st u) 1270 J = n + 1 := by
  have T := W.way u
  have hpc : within [(2679, 2727)] (W.pc u iu) = true := by rcases h.2.2.2.2.2.2 with ⟨h1, -⟩ | ⟨h1, -⟩ <;> rw [h1] <;> rfl
  obtain ⟨J, h1, h2, h3⟩ := T.since_dom ends_dom.1 h.1.le hpc (T.pc_lt h.1)
  refine ⟨J, h1, h2, h.2.1.mono h1.le, ?_⟩
  rw [← h.2.2.2.2.2.1]
  refine (cnt_same h1.le fun m m1 m2 => ?_).symm
  rcases Nat.lt_or_eq_of_le m1 with h4 | h4
  · have := h3 m h4 m2.le
    intro h5; rw [h5] at this; cases this
  · rw [← h4, h2]; decide

/-- **Mates come to one end of a round**, once one of them has heard a ticket below the tasks' number. -/
theorem mates_got (TN : Lanes W N) {t u : Thread k} (hm : Mate t u) {g s T I J : Nat} (hs : s ∈ shufL) (hG : W.Got t g s T I) (hT : T < wd s * sumTo N 32) (hI : I ≤ (W.runs t).length) (hp : W.Past t I) (hJ : J ≤ (W.runs u).length) (hp' : W.Past u J) (hpc : W.pc u J = 2678) (hc : cnt (W.st t) 1270 I = cnt (W.st u) 1270 J) : ∃ g', W.Won N u J s g' T := by
  obtain ⟨g1, g2, g3, g4⟩ := hG
  obtain ⟨⟨K, p, s', v, b0⟩, hx, hs'⟩ := shuf_draw s hs
  change s' = s at hs'; subst hs'
  have hgl : g < (W.runs t).length := g1.trans_le hI
  obtain ⟨j, j1, j2, j3, j4⟩ := joined hx hgl (hp.mono g1) g2 (congrArg id hm.1.symm) hm.2.symm
  obtain ⟨x, q, a, e, mm, l1, -⟩ := (draw_text hx).sh
  have hmk : (line (W.pc t g)).2.mask.isSome := by rw [g2, l1]; rfl
  have hmk' : (line (W.pc u j)).2.mask.isSome := by rw [j3, l1]; rfl
  obtain ⟨⟨a2, -⟩, -⟩ := (prem W).meet hm hgl j1 (hp.mono g1.le) j2 (W.clean (hp.mono g1.le)) (W.clean j2) hmk hmk' trivial j4.symm
  have hcm := a2.cnt 1270 join2678.2.2
  have hjJ : j < J := by
    by_contra hn
    rcases Nat.lt_or_eq_of_le (Nat.le_of_not_lt hn) with h | h
    · have h3 := (W.way u).inside once_ends.2.2.2 h j1.le ((W.way u).pc_lt j1) (by rw [show (W.st u J).pc = 2678 from hpc]; simp) (by rw [← hc, ← g3, hcm])
      rw [show (W.st u j).pc = s' from j3] at h3
      simp only [shufL, List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl | rfl <;> cases h3
    · rw [← h, hpc] at j3; subst j3; simp [shufL] at hs
  obtain ⟨-, -, a3⟩ := (prem W).alike hm hgl j1 (hp.mono g1.le) j2 (W.clean (hp.mono g1)) (W.clean (hp'.mono hjJ)) hmk hmk' trivial j4.symm
  have hsh := List.all_eq_true.1 ans_shared _ hs
  rw [Bool.and_eq_true] at hsh
  have hx0 : (Instr.dsts (line s').2)[0]? = some x := by rw [l1]; rfl
  have e1 := (W.way t).gave hgl (k := 0) (r := x) (by rw [show (W.st t g).pc = s' from g2]; exact hx0) (by decide)
  have e2 := (W.way u).gave j1 (k := 0) (r := x) (by rw [show (W.st u j).pc = s' from j3]; exact hx0) (by decide)
  rw [show (W.st t g).pc = s' from g2] at e1
  rw [show (W.st u j).pc = s' from j3] at e2
  have e3 := a3 0 x (by rw [g2]; exact hx0) (by rw [g2]; exact hsh.1)
  exact ⟨j, (win_out TN hs ⟨hjJ, j3, by rw [← hcm, g3, hc], by rw [e2, ← e3, ← e1]; exact g4⟩ hT hJ hp' hpc).1⟩

/-- **A lane at a gate holds a low ticket of the second matrix**, of the block for which it waits. -/
theorem at_gate (TN : Lanes W N) {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hpc : W.pc t i = 2674 ∨ W.pc t i = 2677) : ∃ s g T, s ∈ shufL ∧ 1310 < s ∧ W.Got t g s T i ∧ T < wd s * sumTo N 32 ∧ W.ρ t i 137890 = T / wd s := by
  have T := W.way t
  obtain ⟨-, -, -, -, h5, h6, h7, -, -, -, -, -⟩ := heads_out
  obtain ⟨m, m1, m2, m3, m4, m5, m6⟩ : ∃ m, m + 1 ≤ i ∧ m < (W.runs t).length ∧ W.Past t (m + 1) ∧ W.pc t (m + 1) = 2671 ∧ cnt (W.st t) 1270 (m + 1) = cnt (W.st t) 1270 i ∧ ∀ v, 100000 ≤ v ∨ v < ans 2671 0 → W.ρ t i v = W.ρ t (m + 1) v := by
    rcases hpc with h | h
    · exact arrived W hi.le hp h (by decide) (by decide +kernel) (by decide) (by decide) (by decide)
    · exact arrived W hi.le hp h (by decide) h5 (by decide) (by decide) (by decide)
  have hpr := came_from W m2 m4 (by decide) (by decide +kernel)
  rw [edges2671.1] at hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr
  obtain ⟨p, p1, p2, p3⟩ : ∃ p, W.pc t m = p ∧ headOf p = 2620 ∧ p < len ∧ 2629 < p ∧ (List.range (p - 2620)).all (fun j => !Nat.beq (2620 + j) 1270) = true := by
    rcases hpr with h | h
    · exact ⟨_, h, h6, by decide, by decide, by decide⟩
    · exact ⟨_, h, h7, by decide, by decide, by decide⟩
  obtain ⟨p3, p4, p5⟩ := p3
  obtain ⟨n, n1, n2, n3, n4, n5, n6⟩ := arrived W m2.le (m3.mono (Nat.le_succ m)) p1 p3 p2 (by omega) (by decide) p5
  obtain ⟨-, -, -, -, -, -, q1, q2⟩ := edges2671
  have h0 : W.ρ t m 137888 = 0 := T.passed1 (q := 2629) (r := 1994) (u := 2678) (c := .var 137888) m2.le p1 p3 (by omega) (by omega) q1 q2 (by simp only [Term.avoids, Bool.or_eq_true, blt_dec, ble_dec, decide_eq_true_eq]; unfold ans; unfold len at p3; omega)
  have k1 : W.ρ t (m + 1) 137890 = W.ρ t (n + 1) 137890 := by
    rw [← n6 137890 (.inl (by omega))]
    by_contra hc
    have : W.pc t (m + 1) = 2620 := head_change W m2 (by decide) (by decide +kernel) hc
    omega
  obtain ⟨s, g, T0, hs, hG, hh⟩ := claimed_by TN claim2 n2 n3 n4 fun s g hs hg hpg hpc => ticket_low (by rcases hs with rfl | rfl <;> simp [shufL]) hg hpg hpc
  rcases hh with ⟨w1, w2, w3, -⟩ | ⟨-, w2⟩
  · exact ⟨s, g, T0, by rcases hs with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp [shufL], by rcases hs with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> decide, hG.mono (by omega) (by rw [n5, cnt_step p1 (by omega), m5]), w1, by rw [m6 _ (.inl (by decide)), k1, w3]⟩
  · rw [n6 _ (.inl (by decide)), w2] at h0; cases h0

/-- What halts at a gate: the poll, which any number from eight times the next block on would answer. -/
theorem halts_gate {t : Thread k} {i j : Nat} {a : Access Loc Empty .thread} (h : W.Halts t i j a) {p q : Nat} (hpq : p = 2674 ∧ q = 0 ∨ p = 2677 ∧ q = 1) (hpc : W.pc t i = p) :
    ¬W.Done t i ∧ ∃ sm c v, a = ⟨gl k (bufA k + (28 + 4 * q)) 4, .read sm (.wait c) v⟩ ∧ ∀ n, n < 2 ^ 32 → 8 * W.ρ t i 137890 + 8 ≤ n → c.eval (.num n) = some true := by
  obtain ⟨sm, c, x, v, g1, g2⟩ := poll_asks h.lt h.past hpq hpc
  have hr := List.getElem?_eq_getElem h.lt
  obtain ⟨m, hm⟩ := h.at_
  have hm := (own_of hr).1 hm
  rw [g1] at hm
  have : j = 1 ∧ a = ⟨gl k (bufA k + (28 + 4 * q)) 4, .read sm (.wait c) v⟩ := by
    have hb := h.blocks
    rcases j with _ | _ | j
    · rcases m with _ | m
      · simp only [List.getElem?_cons_zero, Option.bind_some, Option.some.injEq, Ev.acc.injEq] at hm
        rw [← hm] at hb; cases hb
      · simp at hm
    · rcases m with _ | m
      · simp only [Nat.zero_add, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.bind_some, Option.some.injEq, Ev.acc.injEq] at hm
        exact ⟨rfl, hm.symm⟩
      · simp at hm
    · simp at hm
  obtain ⟨rfl, rfl⟩ := this
  refine ⟨fun hd => ?_, sm, c, v, rfl, g2⟩
  obtain ⟨e, he⟩ := hd ((own_of hr).2 (by rw [g1]; rfl) : ownAt W.runs t i 1 0 = some _)
  exact h.absent hr (by rw [g1]; rfl) he

/-- **Nobody stops at a gate of which a ticket shows that it is open.** -/
theorem gate_open (S : W.Stopped) {t : Thread k} {i j : Nat} {a : Access Loc Empty .thread} (h : W.Halts t i j a) (hw : wp t = 7 ∧ rk t = 0) {p q : Nat} (hpq : p = 2674 ∧ q = 0 ∨ p = 2677 ∧ q = 1) (hpc : W.pc t i = p)
    {v : Thread k} {i' p' x : Nat} {e : W.E} (X : W.Tix v i' p' e x) (hc : ctr v.1 p' = 28 + 4 * q) (hx : 8 * W.ρ t i 137890 + 7 ≤ x % 2 ^ 32) : False := by
  have TN := W.told_lanes
  obtain ⟨hd, sm, c, v0, rfl, hans⟩ := halts_gate h hpq hpc
  have calm : Calm W := calm_of hw h.lt h.past hd (by omega)
  have ho : 28 + 4 * q ∈ ctrL := by rcases hpq with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> decide
  have hC := counted (W := W) ho
  obtain ⟨g1, g2⟩ := ctr_gl W ho
  have hE : e ∈ W.drawn (28 + 4 * q) := mem_drawn.2 ⟨_, _, _, _, X, hc⟩
  -- the last writes are one draw
  have last : ∀ {w l}, l ∈ gl k (bufA k + (28 + 4 * q)) 4 → W.LastW w l → w ∈ W.drawn (28 + 4 * q) := fun {w l} hl hw' => by
    by_cases h0 : W.H.IsInit w
    · exact absurd (W.ha.wf.co_init w e h0 (hC.rmw e hE).2.1 ⟨l, hw'.2.1, (hC.mem_fp hE).2 hl⟩ fun h1 => (hC.rmw e hE).2.2.2.1 (h1 ▸ h0)) (hw'.2.2 e (hC.rmw e hE).2.1 ((hC.mem_fp hE).2 hl))
    · rcases ctr_write ho hw'.2.1 h0 hw'.1 hl with h1 | ⟨u, i2, j2, b, k1, k2, k3, -, -⟩
      · exact mem_drawn.2 h1
      · exact absurd k3 (calm k1 (zero_ev k1 k2).1)
  have one : ∀ {w w' l l'}, l ∈ gl k (bufA k + (28 + 4 * q)) 4 → l' ∈ gl k (bufA k + (28 + 4 * q)) 4 → W.LastW w l → W.LastW w' l' → w = w' := fun {w w' l l'} hl hl' h1 h2 => by
    have m1 := last hl h1
    have m2 := last hl' h2
    by_contra hne
    rcases W.ha.wf.co_total w w' h1.1 h2.1 ⟨l, h1.2.1, (hC.mem_fp m2).2 hl⟩ hne with h3 | h3
    · exact h1.2.2 w' h2.1 ((hC.mem_fp m2).2 hl) h3
    · exact h2.2.2 w h1.1 ((hC.mem_fp m1).2 hl') h3
  obtain ⟨l0, hl0⟩ := List.exists_mem_of_ne_nil _ hC.ne
  obtain ⟨w0, hw0⟩ := S.last_ l0
  have m0 := last hl0 hw0
  obtain ⟨v1, i1, p1, x1, X1, hc1⟩ := mem_drawn.1 m0
  -- and its number is no less
  have hle : x % 2 ^ 32 ≤ x1 % 2 ^ 32 := by
    classical
    rw [tix_num TN X, tix_num TN X1, hc, hc1]
    by_cases h1 : e = w0
    · rw [h1]
    rcases W.ha.wf.co_total e w0 (hC.rmw e hE).2.1 hw0.1 ⟨l0, (hC.mem_fp hE).2 hl0, hw0.2.1⟩ h1 with h2 | h2
    · have := (CountedFp.lt_iff W.ha hC hE m0).1 h2
      unfold rank; convert this.le
    · exact absurd h2 (hw0.2.2 e (hC.rmw e hE).2.1 ((hC.mem_fp hE).2 hl0))
  have hlt : x1 % 2 ^ 32 + 1 < 2 ^ 32 := by
    obtain ⟨-, -, -, h1⟩ := few_draws TN
    have h2 := h1 _ ho
    have h3 := rank_lt m0
    rw [tix_num TN X1, hc1]; omega
  have hev := X1.ev
  rw [hc1] at hev
  have hv : W.H.wv w0 = .num (x1 % 2 ^ 32 + 1) := by
    rw [← Nat.mod_eq_of_lt hlt]
    simp only [Exec.wv, hev, Exec.acc?, Op.mapR, Upd.eval, AtomOp.apply, op_add]; simp
  refine h.number S (fun l hl => ?_) hC.ne (w0 := w0) (by simp only [Exec.fp, hev, Ev.fp]) hv (by rw [g1]; exact hlt) (fun w l hl hw' => one hl hl0 hw' hw0) (hans _ hlt (by omega))
  obtain ⟨j, -, h⟩ := g2 l hl
  obtain ⟨_, _, _, _, _, _, _, hsp, -⟩ := id W.he
  obtain ⟨_, A, _, _, _, rfl⟩ := allocLoc_byte h
  rw [hsp]; rfl

/-- **No lane stops at a round's gate that a mate has passed.** -/
theorem gate_shut (S : W.Stopped) {t u : Thread k} (hm : Mate t u) (hw : wp t = 7 ∧ rk t = 0) {i j J : Nat} {a : Access Loc Empty .thread} (h : W.Halts t i j a) (hpc : W.pc t i = 2674 ∨ W.pc t i = 2677) (hJ : J ≤ (W.runs u).length) (hp : W.Past u J) (hJp : W.pc u J = 2678) (hc : cnt (W.st t) 1270 i = cnt (W.st u) 1270 J) : False := by
  have TN := W.told_lanes
  obtain ⟨s, g, T, h1, h2, h3, h4, h5⟩ := at_gate TN h.lt h.past hpc
  obtain ⟨g', hW⟩ := mates_got TN hm h1 h3 h4 h.lt.le h.past hJ hp hJp hc
  obtain ⟨-, j', rfl, hj⟩ := win_out TN h1 hW.2.1 h4 hJ hp hJp
  obtain ⟨j1, j2⟩ := hj h2
  have l1 := (won_low TN hW).1
  have key : ∀ q, q < 2 → ∃ (v : Thread k) (i' p x : Nat) (e : W.E), W.Tix v i' p e x ∧ ctr v.1 p = 28 + 4 * q ∧ 8 * W.ρ t i 137890 + 7 ≤ x % 2 ^ 32 := fun q hq => by
    obtain ⟨i1, e, m, cd, -, i2, i3, i4⟩ := two_polls hJ hp j1 j2 l1 (28 + 4 * q) (by omega)
    obtain ⟨v, i', p, x, a, X, x1, -, -, x3⟩ := poll_from (queue_in q hq).1 i2 i3 (by omega)
    exact ⟨v, i', p, x, a, X, x1, by rw [h5]; omega⟩
  rcases hpc with hpc | hpc
  · obtain ⟨v, i', p, x, e, X, x1, x2⟩ := key 0 (by decide)
    exact gate_open S h hw (.inl ⟨rfl, rfl⟩) hpc X x1 x2
  · obtain ⟨v, i', p, x, e, X, x1, x2⟩ := key 1 (by decide)
    exact gate_open S h hw (.inr ⟨rfl, rfl⟩) hpc X x1 x2
end World
end Lachesis.MegaMoe
#print axioms Lachesis.MegaMoe.World.gate_shut
