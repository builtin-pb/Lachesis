import Kernels.MegaMoe.Jobs7
import Kernels.MegaMoe.Places5

/-! # The four counters

A ticket is the number of the additions before it, so no ticket is given twice: that a counter does not wrap is shown by counting how often tickets are of tasks. -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World Iv

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C}

def ctrL : List Nat := [28, 32, 36, 40]
theorem ctr_in {c p : Nat} : ctr c p ∈ ctrL := by rcases ctr_mem (c := c) (p := p) with h | h | h | h <;> rw [h] <;> decide
theorem ctr_put : ∀ x ∈ putL, x.2.2 ≤ 28 ∨ 44 ≤ x.2.1 ∨ x.1 ∈ drawL := by decide
theorem draw_role : drawL.all (fun p => Nat.ble 24 p && (List.range 32).all fun j => !(roleAt p).testBit j || Nat.beq j 14) = true := by decide +kernel
theorem bye_role : (barLs 9).all (fun p => Nat.ble 24 p && Nat.blt p len && (Nat.beq p 2729 || (List.range 2).all fun r => !(roleAt p).testBit (14 + r))) = true := by decide +kernel
theorem bye_end : onceOk len [2729] [(2730, 2731), (5923, 5924)] = true := by decide +kernel

namespace World
theorem draw_who {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (h : W.pc t i ∈ drawL) : wp t = 7 ∧ rk t = 0 := by
  have h1 := List.all_eq_true.1 draw_role _ h
  rw [Bool.and_eq_true, ble_dec, decide_eq_true_eq] at h1
  have h2 := W.role hi hp h1.1
  have h3 := List.all_eq_true.1 h1.2 (2 * wp t + rk t) (List.mem_range.2 (by have := W.wp_lt t; have := rk_lt t; omega))
  rw [h2] at h3
  simp only [Bool.not_true, Bool.false_or, Nat.beq_eq] at h3
  have := rk_lt t; omega

/-- A line of the scheduler's before its barrier. -/
theorem fore_sched {t : Thread k} (hw : wp t = 7) {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (h : W.pc t i ∉ [2729, 2730, 5923]) : Fore W t i := by
  have T := W.way t
  have only : ∀ m ≤ i, W.pc t m ∈ barLs 9 → W.pc t m = 2729 := fun m hm h1 => by
    have h2 := List.all_eq_true.1 bye_role _ h1
    simp only [Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq, Bool.or_eq_true, Nat.beq_eq] at h2
    rcases h2.2 with h3 | h3
    · exact h3
    · have h4 := W.role (show m < _ by omega) (hp.mono hm) h2.1.1
      have h5 := List.all_eq_true.1 h3 (rk t) (List.mem_range.2 (rk_lt t))
      rw [show 14 + rk t = 2 * wp t + rk t by omega, h4] at h5; cases h5
  unfold Fore
  rw [ite_eq_right (by omega), ite_eq_left (by omega)]
  refine ⟨?_, fun h1 => h (by rw [only i le_rfl h1]; simp)⟩
  by_contra h0
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero h0
  obtain ⟨j, h1, h2, -⟩ := cntL_last hm
  have h3 := T.inside bye_end h1 hi.le (T.pc_lt hi) (by rw [show (W.st t j).pc = 2729 from only j h1.le h2]; simp) (by
    have : ∀ n ≤ i, cnt (W.st t) len n = 0 := fun n => by
      induction n with
      | zero => intro _; rfl
      | succ n ih => intro hn; simp only [cnt, ih (by omega)]; rw [ite_eq_right]; exact fun h5 => T.goes_len (i := n) (by omega) h5
    rw [this j h1.le, this i le_rfl])
  have h4 : W.pc t i = 2730 ∨ W.pc t i = 5923 := by
    change within _ (W.pc t i) = true at h3
    simp only [within, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq] at h3; omega
  rcases h4 with h4 | h4 <;> exact h (by rw [h4]; simp)

theorem Tix.fore {t : Thread k} {i p x : Nat} {e : W.E} (X : W.Tix t i p e x) : Fore W t i := by
  have := X.low
  refine fore_sched (draw_who X.lt X.past (by rw [X.pc]; exact X.low)).1 X.lt X.past ?_
  rw [X.pc]
  simp only [drawL, List.mem_cons, List.not_mem_nil, or_false] at this ⊢; omega

/-- The draws from the counter at `o`. -/
def Draws (W : World k d C) (o : Nat) (e : W.E) : Prop := ∃ v i p x, W.Tix v i p e x ∧ ctr v.1 p = o
open Classical in
noncomputable def drawn (W : World k d C) (o : Nat) : Finset W.E := W.he.finite_noninitial.toFinset.filter (W.Draws o)
theorem mem_drawn {o : Nat} {e : W.E} : e ∈ W.drawn o ↔ W.Draws o e := by
  classical
  unfold drawn
  rw [Finset.mem_filter, Set.Finite.mem_toFinset]
  exact ⟨fun h => h.2, fun h => ⟨by obtain ⟨v, i, p, x, X, -⟩ := h; exact not_init_own X.ev, h⟩⟩

theorem ctr_gl (W : World k d C) {o : Nat} (ho : o ∈ ctrL) : (gl k (bufA k + o) 4).length = 4 ∧ ∀ l ∈ gl k (bufA k + o) 4, ∃ j < 4, k.allocLoc 1 (bufA k + (o + j)) = some l := by
  have h1 : o ≤ 40 := by simp only [ctrL, List.mem_cons, List.not_mem_nil, or_false] at ho; omega
  refine ⟨(gl_at W (v := bufA k + o) (w := 4) (by omega) (by omega)).1, fun l hl => ?_⟩
  obtain ⟨j, hj, h⟩ := mem_gl hl
  exact ⟨j, hj, by rw [← Nat.add_assoc]; exact h⟩

/-- **Who writes a counter**: a draw, or a clearing behind the farewell. -/
theorem ctr_write {o : Nat} (ho : o ∈ ctrL) {w : W.E} {l : Loc} (hl : W.H.In w l) (hi : ¬W.H.IsInit w) (hw : W.H.Writes w) (hm : l ∈ gl k (bufA k + o) 4) :
    W.Draws o w ∨ ∃ (t : Thread k) (i j : Nat) (b : Access Loc Empty .thread), W.H.ev w = .own t (t, i) j (.acc b) ∧ zeroSt (W.pc t i) = true ∧ Aft W t i ∧ i < (W.runs t).length ∧ W.Past t i := by
  have h1 : o ≤ 40 ∧ 28 ≤ o ∧ o % 4 = 0 := by simp only [ctrL, List.mem_cons, List.not_mem_nil, or_false] at ho; omega
  obtain ⟨j0, h2, h3⟩ := (ctr_gl W ho).2 l hm
  obtain ⟨t, i, j, b, rc, g1, g2, g3, g4, g5, g6 | ⟨y, g6, g7, g8, g9⟩ | ⟨-, g6, -⟩⟩ := writer hl hi hw h3 (by omega)
  · exact .inr ⟨t, i, j, b, g1, g6.1, g6.2, (List.getElem?_eq_some_iff.1 g2).1, g4⟩
  · left
    have hy := (ctr_put y g6).resolve_left (by omega) |>.resolve_left (by omega)
    obtain ⟨x, X⟩ := tix_ev g1 g7.symm hy
    refine ⟨t, i, y.1, x, X, ?_⟩
    have : l ∈ gl k (bufA k + ctr t.1 y.1) 4 := by
      have := X.ev; simp only [Exec.In, Exec.fp, this] at hl; exact hl
    obtain ⟨j3, h4, h5⟩ := (ctr_gl W ctr_in).2 l this
    have h6 := KLaunch.allocLoc_inj h3 h5
    have h7 := ctr_low (c := t.1) (p := y.1)
    omega
  · omega

/-- What is done at a counter by a draw is before whatever clears it. -/
theorem Tix.before {t u : Thread k} {i p x i2 j2 : Nat} {e e2 : W.E} {b : Access Loc Empty .thread} (X : W.Tix t i p e x) (h : W.H.ev e2 = .own u (u, i2) j2 (.acc b)) (ha : Aft W u i2) (hb : W.H.tcgen05 e2 = false) (hg : W.H.proxy e2 = .generic) : W.H.Cause e e2 :=
  W.ha.base_cause (grid_cross X.ev h X.fore ha (by simp [Exec.tcgen05, X.ev]) hb) (proxy_own X.ev (by simp)) hg

/-- An event at a clearing line is a plain store's. -/
theorem zero_ev {t : Thread k} {i j : Nat} {b : Access Loc Empty .thread} {e : W.E} (h : W.H.ev e = .own t (t, i) j (.acc b)) (hz : zeroSt (W.pc t i) = true) : W.H.tcgen05 e = false ∧ W.H.proxy e = .generic := by
  obtain ⟨i', n, rc, h1, h2, h3⟩ := own_pos h
  obtain rfl : i = i' := (Prod.mk.inj h1).2
  have hv := valid_of_ev h (by simp) h2
  obtain ⟨st, hst, h3⟩ := Option.bind_eq_some_iff.1 h3
  obtain ⟨sm, ho⟩ := zero_write W h2 hv hz (List.mem_of_getElem? hst) (List.mem_of_getElem? h3)
  obtain ⟨fp, op⟩ := b
  simp only at ho; subst ho
  exact ⟨by simp [Exec.tcgen05, h], proxy_own h (by simp)⟩

theorem counted {o : Nat} (ho : o ∈ ctrL) : W.H.CountedFp (gl k (bufA k + o) 4) (W.drawn o) where
  ne := by intro h; have := (ctr_gl W ho).1; rw [h] at this; cases this
  writes w l hw hm hl := by
    by_cases hi : W.H.IsInit w
    · exact .inl hi
    right
    rcases ctr_write ho hl hi hw hm with h | ⟨t, i, j, b, g1, g2, g3, -, -⟩
    · exact .inl (mem_drawn.2 h)
    · right
      intro a ha
      obtain ⟨v, i', p, x, X, hc⟩ := mem_drawn.1 ha
      obtain ⟨z1, z2⟩ := zero_ev g1 g2
      have hal : W.H.In a l := by simp only [Exec.In, Exec.fp, X.ev]; rw [← hc] at hm; exact hm
      have hC := X.before g1 g3 z1 z2
      refine W.ha.co_of_cause (by simp [Exec.Writes, Exec.acc?, X.ev, Op.writes, Op.mapR]) hw ⟨l, hal, hl⟩ (fun h => ?_) hC
      subst h
      have := X.ev.symm.trans g1
      injection this with h1 h2
      obtain rfl := h1
      obtain rfl := (Prod.mk.inj h2).2
      have h3 := X.fore
      have h4 := (draw_who X.lt X.past (by rw [X.pc]; exact X.low)).1
      unfold Aft at g3; omega
  rmw a ha := by
    obtain ⟨v, i, p, x, X, rfl⟩ := mem_drawn.1 ha
    refine ⟨by simp [Exec.Reads, Exec.acc?, X.ev, Op.reads, Op.mapR], by simp [Exec.Writes, Exec.acc?, X.ev, Op.writes, Op.mapR], by simp only [Exec.fp, X.ev, Ev.fp], not_init_own X.ev, ?_⟩
    simp only [Exec.wv, X.ev, Exec.acc?, Op.mapR, Upd.eval]; simp
  atomic a ha b hb := by
    obtain ⟨v, i, p, x, X, hc⟩ := mem_drawn.1 ha
    obtain ⟨v', i', p', x', X', hc'⟩ := mem_drawn.1 hb
    have h1 := X.ev; have h2 := X'.ev
    rw [hc] at h1; rw [hc'] at h2
    refine .inl (.of_acc h1 h2 (.inr ⟨?_, ?_⟩) (by simp) (by simp))
    · simp [ScopeIncludes, scope?, acc?, h1, Op.scope?, Op.mapR]
    · simp [ScopeIncludes, scope?, acc?, h2, Op.scope?, Op.mapR]
  uniform := ⟨8, fun l hl => by
    obtain ⟨j, -, h5⟩ := (ctr_gl W ho).2 l hl
    obtain ⟨_, _, _, _, _, _, _, hsp, -⟩ := id W.he
    obtain ⟨_, _, _, _, _, rfl⟩ := allocLoc_byte h5
    rw [hsp]; rfl⟩
  fit a ha m hm := by
    obtain ⟨v, i, p, x, X, hc⟩ := mem_drawn.1 ha
    have hs : ((gl k (bufA k + o) 4).map fun l => (W.H.space l).bits).sum = 32 := by
      have h8 : ∀ l ∈ gl k (bufA k + o) 4, (W.H.space l).bits = 8 := fun l hl => by
        obtain ⟨j, -, h5⟩ := (ctr_gl W ho).2 l hl
        obtain ⟨_, _, _, _, _, _, _, hsp, -⟩ := id W.he
        obtain ⟨_, _, _, _, _, rfl⟩ := allocLoc_byte h5
        rw [hsp]; rfl
      rw [List.map_congr_left h8, List.map_const', List.sum_replicate, (ctr_gl W ho).1]; rfl
    rw [hs]
    have h1 := X.ev
    simp only [Exec.wv, h1, Exec.acc?, Op.mapR, Upd.eval, AtomOp.apply, op_add] at hm
    simp only [Option.getD_some, Val.num.injEq] at hm
    rw [← hm]; exact Nat.mod_lt _ (by decide)
end World
end Lachesis.MegaMoe
