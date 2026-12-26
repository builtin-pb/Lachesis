import Kernels.MegaMoeEightGpus.Pick4

/-!
# The expert, block and rows that a ticket is told with

Two look-ups stand one behind the other: the first tells of experts 0 to 31, the second of 32 to 47, and leaves alone what the first has found. At line 3093 the words are the block's (`cut93`). -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World Arith Look

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C}

/-- A look-up's three numbers at the next head: what is told, if somebody has the block. -/
theorem look_edges : ∀ x ∈ [(look1, 138400), (look2, 138656), (look3, 140192), (look4, 140448)], (x.2, some (Term.var (ans x.1.X 0))) ∈ edge (x.1.X + 2) x.1.q ∧ (x.2 + 1, some (Term.var (ans (x.1.X + 1) 0))) ∈ edge (x.1.X + 2) x.1.q ∧ (x.2 + 2, some (Term.var (ans (x.1.X + 2) 0))) ∈ edge (x.1.X + 2) x.1.q := by decide +kernel
theorem look_past : ∀ x ∈ [(look2, 138400, 138656), (look4, 140192, 140448)], ∀ n < 3, (x.2.2 + n, some (Term.var (x.2.1 + n))) ∈ edge x.1.br x.1.q := by decide +kernel
theorem last_edges : (∀ n < 3, (140712 + n, some (Term.var (138656 + n))) ∈ edge 2941 3093 ∧ (140712 + n, some (Term.var (140448 + n))) ∈ edge 3092 3093) ∧ headOf 2941 = 2933 ∧ headOf 3092 = 3088 := by decide +kernel

namespace World
/-- A head's number that is the last line's own answer. -/
theorem edge_own (W : World k C) {t : Thread k} {j p q v n x : Nat} (hj : j < (W.runs t).length) (hp : W.pc t j = p) (hq : W.pc t (j + 1) = q) (h : (v, some (.var (ans p n))) ∈ edge p q) (hn : n < 8) (hd : (Instr.dsts (line p).2)[n]? = some x) : W.ρ t (j + 1) v = ((W.st t (j + 1)).regs x).getD 0 := by
  rw [(W.way t).enters' hj hp hq rfl h]
  simp only [Term.eval, bump]
  rw [ite_eq_left (by unfold ans; omega), show ans p n - ans p 0 = n by unfold ans; omega, hd]; rfl

/-- A head's number stays on the way to a line that is not its head. -/
theorem keep_big (W : World k C) {t : Thread k} {j v : Nat} (hj : j < (W.runs t).length) (hv : 100000 ≤ v) (h : ownBy (W.pc t (j + 1)) v ≠ true) : W.ρ t (j + 1) v = W.ρ t j v :=
  (W.way t).keep hj (fun h1 => by have := (W.way t).pc_lt hj; unfold ans at h1; unfold len at this; omega) (by simpa using h)

/-- **At a look-up's end**: its three numbers are the block's, or it had none of its lanes'. -/
theorem looked (S : Sums W) {L : Lk} {o : Nat} (hx : (L, o) ∈ [(look1, 138400), (look2, 138656), (look3, 140192), (look4, 140448)]) {t : Thread k} {j e : Nat} (hj : j < (W.runs t).length) (hp : W.Past t (j + 1)) (hq : W.pc t (j + 1) = L.q) (he : Has_ k C (W.ρ t j L.b) e) :
    (if L.d ≤ e ∧ e < L.d + 32 then W.ρ t (j + 1) o = e ∧ W.ρ t (j + 1) (o + 1) = W.ρ t j L.b - off (rowsX k C) e ∧ W.ρ t (j + 1) (o + 2) = Arith.tall (rowsX k C e) (W.ρ t j L.b - off (rowsX k C) e) else W.pc t j = L.br) := by
  have h : L ∈ looks := by
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hx
    rcases hx with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp [looks]
  obtain ⟨e1, e2, e3⟩ := look_edges _ hx
  simp only at e1 e2 e3
  have X := look_text h
  obtain ⟨⟨o1, o2, o3, o4, o5, o6, o7, o8⟩, -⟩ := look_in L h
  have hpr := came_from W hj hq (by unfold tlen; omega) (by omega) X.preds.2
  rw [X.preds.1] at hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr
  have hpj := hp.mono (Nat.le_succ j)
  obtain ⟨r, l1, l2⟩ := brOk_is X.jump
  have hv := voted' S h hj.le hpj (by rcases hpr with h | h <;> omega) (by rcases hpr with h | h <;> omega) he
  split
  · rename_i hr
    rw [ite_eq_left hr] at hv
    have h32 : 2 ^ (e - L.d) < 2 ^ 32 := Nat.pow_lt_pow_right (by decide) (by omega)
    rcases hpr with h1 | h1
    · exfalso
      have := (took_br hj h1 l1 l2).1 (by rw [hq]; omega)
      simp only [Term.eval, op_eq, hv] at this
      have := ite10 this
      rw [Nat.mod_eq_of_lt h32] at this
      exact absurd this (Nat.pos_iff_ne_zero.1 (Nat.two_pow_pos _))
    · have hl : L.X + 2 < len := by unfold len; omega
      obtain ⟨g1, g2, g3, g4⟩ := to_head W hj.le h1 hl
      have hh := X.heads (L.X + 2) (by omega) (by omega)
      rw [hh] at g1 g2 g3 g4
      -- the block's number stays
      have hb : ∀ n < 3, W.pc t (j - (2 - n)) = L.X + n ∧ W.ρ t (j - (2 - n)) L.b = W.ρ t j L.b := fun n hn => by
        have h2 : W.pc t (j - (2 - n)) = L.X + n := by rw [g3 _ (by omega) (by omega)]; omega
        refine ⟨h2, ?_⟩
        obtain ⟨-, -, -, c4⟩ := to_head W (show j - (2 - n) ≤ _ by omega) h2 (by unfold len; omega)
        rw [X.heads (L.X + n) (by omega) (by omega)] at c4
        rw [c4 _ (.inl o8), g4 _ (.inl o8)]; congr 1; omega
      have tl : ∀ n < 3, W.ρ t j (ans (L.X + n) 0) = W.ρ t (j - (2 - n) + 1) (ans (L.X + n) 0) ∨ n = 2 := fun n hn => by
        by_cases h2 : n = 2
        · exact .inr h2
        · obtain ⟨-, -, b3⟩ := ans_back W hj.le h1 hl (s := L.X + n) (by rw [hh]; omega) (by omega)
          rw [b3, show j - (L.X + 2 - (L.X + n)) = j - (2 - n) by omega]; exact .inl rfl
      have T0 := tells S h (i := j - 2) (e := e) (by omega) (hp.mono (by omega)) (by rw [(hb 0 (by decide)).2]; exact he) hr
      have T1 := tells S h (i := j - 1) (e := e) (by omega) (hp.mono (by omega)) (by rw [(hb 1 (by decide)).2]; exact he) hr
      have T2 := tells S h (i := j) (e := e) hj hp he hr
      have av : ∀ n < 2, (Term.var (ans (L.X + n) 0)).avoids (ans (L.X + 2) 0) (ans (L.X + 2) 8) = true := fun n hn => by simp only [Term.avoids, Bool.or_eq_true, blt_dec, ble_dec, decide_eq_true_eq]; unfold ans; omega
      refine ⟨?_, ?_, ?_⟩
      · rw [edge_far W hj h1 hq rfl e1 (av 0 (by decide))]
        exact ((tl 0 (by decide)).resolve_right (by decide)).trans (T0.1 (hb 0 (by decide)).1)
      · rw [edge_far W hj h1 hq rfl e2 (av 1 (by decide))]
        refine ((tl 1 (by decide)).resolve_right (by decide)).trans ((T1.2.1 (hb 1 (by decide)).1).trans ?_)
        rw [show j - 1 = j - (2 - 1) from rfl, (hb 1 (by decide)).2]
      · obtain ⟨x, p, a, b, m, k1, -⟩ := X.tells _ _ (.tail _ (.tail _ (.head _)))
        rw [edge_own W hj h1 hq e3 (by decide) (by rw [k1]; rfl), ← T2.2.2 h1, ans_is W hj (by unfold ans; unfold len at hl; omega) (by rw [h1]; exact ⟨le_rfl, by unfold ans; omega⟩), h1, Nat.sub_self, k1]
        rfl
  · rename_i hr
    refine hpr.resolve_right fun h1 => ?_
    rw [ite_eq_right hr] at hv
    have hl : L.X + 2 < len := by unfold len; omega
    have := (W.way t).passed1 (i := j) (p := L.X + 2) (q := L.br) hj.le h1 hl (by rw [X.heads _ (by omega) (by omega)]; omega) (by omega) l1 l2 (by simp only [Term.avoids, Bool.and_true, Bool.or_eq_true, blt_dec, ble_dec, decide_eq_true_eq]; unfold ans; omega)
    simp only [Term.eval, op_eq] at this
    rw [hv] at this; cases this

theorem cut_of {b e : Nat} (he : Has_ k C b e) : CutAt k C b e (b - off (rowsX k C) e) (Arith.tall (rowsX k C e) (b - off (rowsX k C) e)) := by
  obtain ⟨h1, h2, h3⟩ := he
  have h4 : rowsX k C e = rowsFor k C e := by rw [rowsX, ite_eq_left h1]
  rw [off_succ, h4] at h3
  exact ⟨h1, by omega, by rw [← offX k C h1.le]; omega, by rw [h4]⟩

/-- **Behind both look-ups the numbers are the block's.** -/
theorem looked2 (S : Sums W) {L L' : Lk} {o o' : Nat} (hx : (L, o, L', o') ∈ [(look1, 138400, look2, 138656), (look3, 140192, look4, 140448)]) {t : Thread k} {j : Nat} (hj : j < (W.runs t).length) (hp : W.Past t (j + 1)) (hq : W.pc t (j + 1) = L'.q) :
    CutAt k C (W.ρ t j L'.b) (W.ρ t (j + 1) o') (W.ρ t (j + 1) (o' + 1)) (W.ρ t (j + 1) (o' + 2)) := by
  have hx' : (L, o) ∈ [(look1, 138400), (look2, 138656), (look3, 140192), (look4, 140448)] ∧ (L', o') ∈ [(look1, 138400), (look2, 138656), (look3, 140192), (look4, 140448)] ∧ L' ∈ looks ∧ L.b = L'.b ∧ L.q = L'.hd ∧ L.d = 0 ∧ L'.d = 32 ∧ (L', o, o') ∈ [(look2, 138400, 138656), (look4, 140192, 140448)] ∧ 100000 ≤ o := by
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hx
    rcases hx with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;> refine ⟨by simp, by simp, by simp [looks], rfl, rfl, rfl, rfl, by simp, by decide⟩
  obtain ⟨x1, x2, h', bb, qq, d0, d1, x3, big⟩ := hx'
  have X := look_text h'
  obtain ⟨⟨o1, o2, o3, o4, o5, o6, o7, o8⟩, -⟩ := look_in L' h'
  have hpr := came_from W hj hq (by unfold tlen; omega) (by omega) X.preds.2
  rw [X.preds.1] at hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr
  have hpj := hp.mono (Nat.le_succ j)
  have hin : L'.hd ≤ W.pc t j ∧ W.pc t j < L'.q := by rcases hpr with h | h <;> omega
  obtain ⟨-, hlt⟩ := tile_same S h' ⟨rfl, rfl⟩ hj.le hj.le hpj hpj hin hin rfl
  obtain ⟨e, he⟩ := has_some hlt
  have h2 := looked S x2 hj hp hq he
  by_cases hr : L'.d ≤ e ∧ e < L'.d + 32
  · rw [ite_eq_left hr] at h2
    rw [h2.1, h2.2.1, h2.2.2]; exact cut_of he
  · rw [ite_eq_right hr] at h2
    have hl : L'.br < len := by unfold len; omega
    obtain ⟨g1, g2, g3, g4⟩ := to_head W hj.le h2 hl
    rw [X.heads _ (by omega) (by omega)] at g1 g2 g3 g4
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (not_first W (t := t) (i := j - (L'.br - L'.hd)) (by rw [g2]; unfold tlen; omega))
    rw [hm] at g2 g4
    have hbm : W.ρ t (m + 1) L.b = W.ρ t m L.b := keep_big W (by omega) (by rw [bb]; exact o8) fun h0 => by
      have := own_head h0 (by rw [g2]; unfold len; omega)
      rw [g2] at this
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hx
      rcases hx with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;> revert this <;> decide
    have hb : W.ρ t j L'.b = W.ρ t m L.b := by rw [g4 _ (.inl o8), ← bb, hbm]
    have h3 := looked S x1 (j := m) (by omega) (hp.mono (by omega)) (by rw [qq]; exact g2) (by rw [← hb]; exact he)
    rw [ite_eq_left (by have := he.1; omega)] at h3
    have e4 := look_past _ x3
    simp only at e4
    have ev : ∀ n < 3, W.ρ t (j + 1) (o' + n) = W.ρ t (m + 1) (o + n) := fun n hn => by
      rw [edge_far W hj h2 hq rfl (e4 n hn) (by simp only [Term.avoids, Bool.or_eq_true, blt_dec, ble_dec, decide_eq_true_eq]; unfold ans; unfold len at hl; omega)]
      exact g4 _ (.inl (by omega))
    have e5 := ev 0 (by decide); have e6 := ev 1 (by decide); have e7 := ev 2 (by decide)
    simp only [Nat.add_zero] at e5
    rw [e5, e6, e7, h3.1, h3.2.1, h3.2.2, hb]
    rw [hb] at he; exact cut_of he

/-- **At line 3093 the words of a task are its block's.** -/
theorem cut93 (S : Sums W) {t : Thread k} {j : Nat} (hj : j < (W.runs t).length) (hp : W.Past t (j + 1)) (hq : W.pc t (j + 1) = 3093) (h : W.pc t j ≠ 3004) :
    CutAt k C (W.ρ t (j + 1) 140710) (W.ρ t (j + 1) 140712) (W.ρ t (j + 1) 140713) (W.ρ t (j + 1) 140714) := by
  have hpr := came_from W hj hq (by decide) (by decide) heads93.2.1
  rw [heads93.1] at hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr
  have hpj := hp.mono (Nat.le_succ j)
  obtain ⟨le, h41, h92⟩ := last_edges
  have own : ¬ownBy 2933 138146 = true ∧ ¬ownBy 3088 139938 = true := by decide +kernel
  -- back at the look-ups' end
  have back : ∀ {p q b : Nat}, W.pc t j = p → p < 3245 → headOf p = q → 0 < q → 100000 ≤ b → ¬ownBy q b = true → ∃ m, m + 1 ≤ j ∧ W.pc t (m + 1) = q ∧ W.ρ t j b = W.ρ t m b ∧ ∀ v, 100000 ≤ v → W.ρ t j v = W.ρ t (m + 1) v := fun {p q b} h1 h2 h3 h4 h5 h6 => by
    obtain ⟨g1, g2, g3, g4⟩ := to_head W hj.le h1 (by unfold len; omega)
    have := headOf_le p
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (not_first W (t := t) (i := j - (p - headOf p)) (by rw [g2, h3]; unfold tlen; omega))
    rw [hm] at g2 g4
    rw [h3] at g2
    exact ⟨m, by omega, g2, by rw [g4 _ (.inl h5), keep_big W (by omega) h5 (by rw [g2]; exact h6)], fun v hv => g4 v (.inl hv)⟩
  rcases hpr with h1 | h1 | h1
  · obtain ⟨m, m1, m2, m3, m4⟩ := back (b := 138146) h1 (by decide) h41 (by decide) (by decide) own.1
    have h2 := looked2 S (L := look1) (o := 138400) (L' := look2) (o' := 138656) (by simp) (j := m) (by omega) (hp.mono (by omega)) m2
    have e : ∀ n < 3, W.ρ t (j + 1) (140712 + n) = W.ρ t (m + 1) (138656 + n) := fun n hn => by
      rw [edge_far W hj h1 hq rfl (le n hn).1 (by simp only [Term.avoids, Bool.or_eq_true, blt_dec, ble_dec, decide_eq_true_eq]; unfold ans; omega)]
      exact m4 _ (by omega)
    have e0 := e 0 (by decide); have e1 := e 1 (by decide); have e2 := e 2 (by decide)
    simp only [Nat.add_zero, Nat.reduceAdd] at e0 e1 e2
    rw [edge_far W hj h1 hq rfl edges93.1.2.2 (by decide), e0, e1, e2]
    change CutAt k C (W.ρ t j 138146) _ _ _
    rw [m3]; exact h2
  · exact absurd h1 h
  · obtain ⟨m, m1, m2, m3, m4⟩ := back (b := 139938) h1 (by decide) h92 (by decide) (by decide) own.2
    have h2 := looked2 S (L := look3) (o := 140192) (L' := look4) (o' := 140448) (by simp) (j := m) (by omega) (hp.mono (by omega)) m2
    have e : ∀ n < 3, W.ρ t (j + 1) (140712 + n) = W.ρ t (m + 1) (140448 + n) := fun n hn => by
      rw [edge_far W hj h1 hq rfl (le n hn).2 (by simp only [Term.avoids, Bool.or_eq_true, blt_dec, ble_dec, decide_eq_true_eq]; unfold ans; omega)]
      exact m4 _ (by omega)
    have e0 := e 0 (by decide); have e1 := e 1 (by decide); have e2 := e 2 (by decide)
    simp only [Nat.add_zero, Nat.reduceAdd] at e0 e1 e2
    rw [edge_own W hj h1 hq edges93.2.2.2.2 (by decide) dsts92.2.2, spin_regs hj hpj h1 (2302, W.ρ t j 139938) (by simp), e0, e1, e2]
    change CutAt k C (W.ρ t j 139938) _ _ _
    rw [m3]; exact h2

theorem kind_edge : (140707, some (Term.lit 0)) ∈ edge 3004 3093 := by decide +kernel
/-- **A task that is one has 1 to 192 rows**, and a block of the experts'. -/
theorem kind_rows (S : Sums W) {t : Thread k} : ∀ i ≤ (W.runs t).length, W.Past t i → W.ρ t i 140707 = 0 ∨ (1 ≤ W.ρ t i 140714 ∧ W.ρ t i 140714 ≤ 192 ∧ W.ρ t i 140710 < blocksTo k C 48) := fun i => by
  induction i with
  | zero => intro _ _; left; exact zero_at W t (by decide)
  | succ j ih =>
    intro hi hp
    by_cases h : W.pc t (j + 1) = 3093
    · by_cases h1 : W.pc t j = 3004
      · exact .inl (edge_far W hi h1 h rfl kind_edge rfl)
      · right
        obtain ⟨h2, h3, h4, h5⟩ := cut93 S hi hp h h1
        have h6 := tall_pos.2 h3
        have h7 := off_mono (N := rowsFor k C) (show W.ρ t (j + 1) 140712 + 1 ≤ 48 by omega)
        have h8 := (tall_le (rowsFor k C (W.ρ t (j + 1) 140712)) (W.ρ t (j + 1) 140713)).2
        rw [off_succ] at h7
        rw [h5]
        refine ⟨h6, h8, ?_⟩
        rw [h4]; unfold blocksTo at *; omega
    · have own : ∀ v ∈ [140707, 140710, 140714], headOfVar v = some 3093 ∧ 100000 ≤ v := by decide +kernel
      have e : ∀ v ∈ [140707, 140710, 140714], W.ρ t (j + 1) v = W.ρ t j v := fun v hv => by
        obtain ⟨h1, h2⟩ := own v hv
        refine (W.way t).same h1 h2 (Nat.le_succ j) hi fun m a b => ?_
        obtain rfl : m = j + 1 := by omega
        exact h
      rw [e 140707 (by simp), e 140710 (by simp), e 140714 (by simp)]
      exact ih (by omega) (hp.mono (Nat.le_succ j))
end World
end Lachesis.MegaMoeEightGpus
