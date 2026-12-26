import Kernels.MegaMoeEightGpus.CellsT8

/-! # How loads and products are told to be over -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C} {t u : Thread k} {i ia n c x y : Nat} {e i0 : W.E}

namespace World
theorem cntL_back {st : Nat → State} : ∀ i, cntL backL st i = cnt st 4911 i + cnt st 5685 i + cnt st 6495 i + cnt st 6500 i
  | 0 => rfl
  | i + 1 => by
    change cntL backL st i + (if (st i).pc ∈ backL then 1 else 0) = _
    rw [cntL_back i]
    simp only [cnt, backL, List.mem_cons, List.not_mem_nil, or_false]
    split_ifs <;> omega
theorem ep_back (h : 8 ≤ wp t) : weigh (W.st t) [(3436, 1), (4911, -1), (5685, -1), (6495, -1), (6500, -1)] i = (W.rnd t i : Int) - (cntL backL (W.st t) i : Int) := by
  rw [cntL_back]
  simp only [weigh, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  unfold rnd; rw [ep_K h]
  omega

/-- **When a lane gives the accumulator back, its loads of the round are over**: before that it crosses the before-fence, and each load has been waited for before it. -/
theorem load_out (TN : Sums W) (NC : Counted W.X) {v : Val} (h : W.H.ev e = .unit i0 ⟨[k.own (.cell c x y)], .read .weak (.feed .tmem) v⟩) (h0 : W.H.ev i0 = .own t (t, i) 0 (.issue .tcLd)) (hw : 8 ≤ wp t) (hpc : W.pc t i ∈ tcL) (hn : W.rnd t i = n + 1)
    (hi : ia < (W.runs t).length) (hp : W.Past t ia) (hb : W.pc t ia ∈ backL) (hr : W.rnd t ia = n + 1) : ∃ (f : W.E), 3 ≤ ia ∧ W.H.ev f = .own t (t, ia - 3) 0 (.fence .tcBefore) ∧ W.H.BaseCause e f := by
  have T := W.way t
  have hi0 := in_runs h0
  have hx := List.all_eq_true.1 ld_wait _ hpc
  rw [Bool.and_eq_true, decide_eq_true_eq] at hx
  obtain ⟨hx1, hx2⟩ := hx
  obtain ⟨n0, -, hx2⟩ := List.any_eq_true.1 hx2
  rw [Bool.and_eq_true] at hx2
  obtain ⟨hx2, hx3⟩ := hx2
  obtain ⟨q1, q2, q3, q4, q5⟩ := back_fence _ hb
  -- the load comes first
  have k1 := T.pot onceBack hi0.le ((by decide : ∀ p ∈ tcL, p < tlen) _ hpc) hx1
  have k2 := T.pot onceBack hi.le q4 q5
  rw [ep_back hw, hn] at k1
  rw [ep_back hw, hr] at k2
  have hlt : i < ia := by
    by_contra hc
    rcases Nat.lt_or_eq_of_le (show ia ≤ i by omega) with h1 | rfl
    · have h2 : cntL backL (W.st t) (ia + 1) = cntL backL (W.st t) ia + 1 := by simp only [cntL]; rw [ite_eq_left (show (W.st t ia).pc ∈ backL from hb)]
      have h3 := cntL_mono (L := backL) (st := W.st t) (show ia + 1 ≤ i by omega)
      omega
    · exact (by decide : ∀ q ∈ backL, q ∉ tcL) _ hb hpc
  -- on to the wait for it
  have fwd : ∀ j ≤ n0, i + j < ia ∧ W.pc t (i + j) = W.pc t i + j := by
    intro j
    induction j with
    | zero => intro _; exact ⟨hlt, rfl⟩
    | succ j ih =>
      intro hj
      obtain ⟨h1, h2⟩ := ih (by omega)
      have h3 := List.all_eq_true.1 hx2 j (List.mem_range.2 (by omega))
      have h4 := List.all_eq_true.1 hx2 (j + 1) (List.mem_range.2 (by omega))
      simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, Nat.beq_eq] at h3 h4
      have h5 := h3.2.resolve_left (by omega)
      have h6 : W.pc t (i + j + 1) = W.pc t i + j + 1 := by
        rcases T.goes (i := i + j) (by omega) with h7 | ⟨h7, -⟩
        · exact (T.goes_len (i := i + j + 1) (by omega) h7).elim
        · rw [show (W.st t (i + j)).pc = _ from h2, h5] at h7; exact List.mem_singleton.1 h7
      refine ⟨?_, by rw [← Nat.add_assoc]; exact h6⟩
      by_contra h7
      obtain rfl : i + j + 1 = ia := by omega
      have h8 := h4.1.1
      rw [List.any_eq_false] at h8
      exact h8 _ hb (by rw [Nat.beq_eq, h6]; omega)
  obtain ⟨f1, f2⟩ := fwd n0 le_rfl
  obtain ⟨g1, g2⟩ := T.stretch hi.le rfl (q4.trans (by decide))
  have g3 : ∀ m ≤ 3, W.pc t (ia - m) = W.pc t ia - m := fun m hm => g2 m (by have q2 : headOf (W.st t ia).pc ≤ (W.st t ia).pc - 3 := q2; have q3 : 3 < (W.st t ia).pc := q3; omega)
  have h3 : 3 ≤ ia := by have q2 : headOf (W.st t ia).pc ≤ (W.st t ia).pc - 3 := q2; have q3 : 3 < (W.st t ia).pc := q3; omega
  have hs : i + n0 < ia - 3 := by
    by_contra hc
    have h4 := g3 (ia - (i + n0)) (by omega)
    rw [show ia - (ia - (i + n0)) = i + n0 by omega, f2] at h4
    have h5 := List.all_eq_true.1 hx2 n0 (List.mem_range.2 (by omega))
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h5
    have h6 := h5.1.2
    rw [List.any_eq_false] at h6
    refine h6 (ia - (i + n0)) (List.mem_range.2 (by omega)) (List.any_eq_true.2 ⟨W.pc t ia, hb, ?_⟩)
    rw [Bool.and_eq_true, Nat.beq_eq, Nat.beq_eq]; exact ⟨by omega, rfl⟩
  have there : ∀ {m : Nat} {x : Ev Loc} {s : Nat}, m < ia → ((W.runs t)[m]?).bind (fun r => (r.own[s]?).bind (·[0]?)) = some x → ∃ e, W.H.ev e = .own t (t, m) s x := fun {m x s} hm h => by
    obtain ⟨r, h4, h5⟩ := Option.bind_eq_some_iff.1 h
    exact hp m (by omega) ((own_of h4).2 h5)
  have good : ∀ {m : Nat}, m < ia → ∃ r, (W.runs t)[m]? = some r ∧ r.fails = false := fun {m} hm => ⟨_, List.getElem?_eq_getElem (by omega), W.fine_all TN NC (List.getElem?_eq_getElem (by omega)) (hp m (by omega))⟩
  -- the wait
  obtain ⟨s, hsv⟩ : ∃ s, W.H.ev s = .own t (t, i + n0) 2 (.asyncWait (.tc false)) := by
    obtain ⟨r, r1, r2⟩ := good f1
    refine there f1 ?_
    rw [r1, Option.bind_some]
    split at hx3
    · rename_i hln
      obtain ⟨told, pick, h4⟩ := (W.nx r1).took (show line (W.st t (i + n0)).pc = _ from (congrArg line f2).trans hln) r2
      simp only [Instr.step] at h4
      rcases meet_two h4 with ⟨l2, -, h5⟩ | h5
      · rw [h5]; rfl
      · exfalso; rw [fails_iff, h5] at r2; exact r2 [.fail] (by simp) (by simp)
    · cases hx3
  -- the fence
  obtain ⟨f, hf⟩ : ∃ f, W.H.ev f = .own t (t, ia - 3) 0 (.fence .tcBefore) := by
    obtain ⟨r, r1, r2⟩ := good (show ia - 3 < ia by omega)
    refine there (by omega) ?_
    rw [r1, Option.bind_some]
    split at q1
    · rename_i hln
      obtain ⟨told, pick, h4⟩ := (W.nx r1).took (show line (W.st t (ia - 3)).pc = _ from (congrArg line (g3 3 le_rfl)).trans hln) r2
      have h4 := (Prod.mk.inj (Option.some.inj h4)).1
      rw [← h4]; rfl
    · cases q1
  refine ⟨f, h3, hf, ?_⟩
  obtain ⟨s', h4, h5⟩ := Issued.wait_before (w := false) (x := e) ⟨by simp [Exec.issueOf, h], by simp [Exec.asyncOp, h0]⟩ (by simp [Exec.obj, Exec.acc?, h, Op.obj]) hsv hf (po h0 hsv (.inl (by
    have : n0 ≠ 0 := by
      rintro rfl
      rw [Nat.add_zero] at hx3
      have h9 := List.all_eq_true.1 lds_ok _ hpc
      unfold ldOk at h9
      split at h9
      · rename_i hln; rw [hln] at hx3; cases hx3
      · cases h9
    omega))) (po hsv hf (.inl hs))
  exact h4.reach.path h5
end World
end Lachesis.MegaMoeEightGpus
