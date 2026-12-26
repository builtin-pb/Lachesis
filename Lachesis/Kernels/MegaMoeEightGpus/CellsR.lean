import Kernels.MegaMoeEightGpus.CellsQ
import Kernels.MegaMoeEightGpus.StageZ

/-! # The orders between the uses of a cell -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C} {t u s : Thread k} {i i' j j' n n' c x y : Nat} {e e' f g q a i0 i1 : W.E}

theorem line2318 : (match line 2364 with | (none, .commit _ (some _)) => true | _ => false) = true := by decide +kernel
theorem lines_back : ∀ q ∈ backL, (match line q with | (none, .arrive ..) => true | _ => false) = true ∧ within [(3460, 5763), (6492, 6502)] q = true := by decide +kernel

namespace World
/-- The signal at a round's end is a commit's. -/
theorem commit_hit {o : Nat} {b : Upd} (h : Hit W t i c o b a i0) (hpc : W.pc t i = 2364) (hi : i < (W.runs t).length) : (∃ v, W.H.ev a = .unit i0 (.signal (mb k c o) b v)) ∧ ∃ j, W.H.ev i0 = .own t (t, i) j (.issue .commit) := by
  have hr := List.getElem?_eq_getElem hi
  have hv := hit_valid h hr
  have hl := line2318
  split at hl
  swap
  · cases hl
  rename_i x m hln
  obtain ⟨_, _, _, -, -, -, h1⟩ := (W.nx hr).rec_commit (show line (W.st t i).pc = _ from (congrArg line hpc).trans hln) hv
  have no : ∀ {e : W.E} {j : Nat} {z : Ev Loc}, W.H.ev e = .own t (t, i) j z → z = .issue .commit := fun {e j z} h2 => by
    obtain ⟨i2, n, rc, h3, h4, h5⟩ := own_pos h2
    cases h3
    obtain rfl := Option.some.inj (hr.symm.trans h4)
    obtain ⟨st, h6, h7⟩ := Option.bind_eq_some_iff.1 h5
    have h6 := List.mem_of_getElem? h6
    rw [h1, List.mem_singleton] at h6; subst h6
    obtain ⟨_, -, h8⟩ := List.mem_map.1 (List.mem_of_getElem? h7); exact h8.symm
  rcases h.upd with ⟨-, sm, w, v, h2, -⟩ | ⟨v, h2⟩
  · cases no h2
  · obtain ⟨-, -, -, n, y, h3, -⟩ := hit_issue h (e0 := i0) (by simp [Exec.issueOf, h2]) hr
    exact ⟨⟨v, h2⟩, 0, by rw [h3, no h3]⟩
/-- The line by which a lane gives the accumulator back arrives itself. -/
theorem back_hit {o : Nat} (h : Hit W t i c o (.mb 1 0) a i0) (hpc : W.pc t i ∈ backL) (hi : i < (W.runs t).length) : ∃ y, W.H.ev a = .own t (t, i) 0 (.acc y) ∧ W.H.tcgen05 a = false := by
  have hr := List.getElem?_eq_getElem hi
  have hv := hit_valid h hr
  rcases h.upd with ⟨-, sm, w, v, h2, -⟩ | ⟨v, h2⟩
  · exact ⟨_, h2, by simp [Exec.tcgen05, h2]⟩
  · exfalso
    obtain ⟨-, h3, -⟩ := hit_issue h (e0 := i0) (by simp [Exec.issueOf, h2]) hr
    have hl := (lines_back _ hpc).1
    split at hl
    · rename_i hln
      obtain ⟨told, pick, h4⟩ := (W.nx hr).step_of hln hv
      simp only [Instr.step] at h4
      replace h4 := bind_iff.1 h4; obtain ⟨_, -, h4⟩ := h4
      replace h4 := bind_iff.1 h4; obtain ⟨_, -, h4⟩ := h4
      replace h4 := bind_iff.1 h4; obtain ⟨_, -, h4⟩ := h4
      replace h4 := bind_iff.1 h4; obtain ⟨_, -, h4⟩ := h4
      replace h4 := bind_iff.1 h4; obtain ⟨_, -, h4⟩ := h4
      exact h3 (by rw [← (Prod.mk.inj (Option.some.inj h4)).1])
    · cases hl

/-- **The matrix unit's work of a round is told by every later wait for that accumulator to be full.** -/
theorem prod_told (TN : Sums W) {o0 : AsyncOp} (h0 : W.H.ev i0 = .own t (t, i) 0 (.issue o0)) (hc : o0.committed = true) (hm : W.pc t i ∈ matLs) (hn : W.rnd t i = n' + 1) (he : W.H.issueOf e = some i0) (ho : W.H.obj e = false)
    {fp : List Loc} {sm : Strength Rd} {cd : Cond} {v : Val} (hq : W.H.ev q = .own s (s, j) 1 (.acc ⟨fp, .read sm (.wait cd) v⟩)) (hpc : W.pc s j = 3458) (hr : W.rnd s j = n + 1) (hn' : n' ≤ n) (hs : n' % 2 = n % 2) (hl : ld t.1 = ld s.1) : W.H.BaseCause e q := by
  obtain ⟨⟨u, iu, a, ia, h1, h2, h3, h4, h5, h6, h7, h8, h9, -, h10⟩, -⟩ := tfull_heard TN hq hpc hr hn' hs
  obtain ⟨⟨v1, h11⟩, j1, h12⟩ := commit_hit h9.hit h3 h1
  obtain rfl : t = u := mat_lane (in_runs h0) h1 (past_of h0) h2 (List.mem_append_left _ hm) (by rw [h3]; decide) (hl.trans h7.symm)
  have hlt := before_commit (in_runs h0) (past_of h0) hm hn h3 h5
  have hcb : W.H.CompletedBy e a := ⟨ho, .inr ⟨i0, o0, ⟨he, by simp [Exec.asyncOp, h0]⟩, by
    unfold Exec.TrackedByArm; rw [h11]
    exact ⟨po h0 h12 (.inl hlt), .inl ⟨by simp [Exec.asyncOp, h12], hc⟩⟩⟩⟩
  exact hcb.reach.path (h10.base (by rintro ⟨_, _, _, _, h⟩; rw [h11] at h; cases h) (not_restrictedFence_acc hq))

/-- **A lane's loads of a round are told by the fence behind every later wait for that accumulator to be empty.** -/
theorem load_told (TN : Sums W) (NC : Counted W.X) {o0 : AsyncOp} (h0 : W.H.ev i0 = .own t (t, i) 0 (.issue o0)) (hc : o0.tcgen05 = true) (hm : W.pc t i ∈ matLs) (hn : W.rnd t i = n' + 1) (hs8 : 8 ≤ wp s) (hl : ld s.1 = ld t.1) (hlt : n < n') (hs : n % 2 = n' % 2) :
    ∃ (ia : Nat) (a : W.E), ia < (W.runs s).length ∧ W.Past s ia ∧ W.pc s ia ∈ backL ∧ W.rnd s ia = n + 1 ∧ (∃ y, W.H.ev a = .own s (s, ia) 0 (.acc y)) ∧ (3 ≤ ia → ∀ {f}, W.H.ev f = .own s (s, ia - 3) 0 (.fence .tcBefore) → ∀ {e}, W.H.BaseCause e f → (∃ l, W.H.In e l ∧ W.H.space l = .tmem) → W.H.BaseCause e i0) := by
  obtain ⟨jw, q, f0, fp, sm, cd, v, h1, h2, h3, h4, h5, h6⟩ := mat_open TN NC h0 hc hm
  obtain ⟨iu, a, g1, g2, g3, g4, g5⟩ := tempty_heard (n := n') (n' := n) TN h4 (.inl ⟨h2, h3.trans hn⟩) hlt hs hs8 hl
  obtain ⟨y, g6, g7⟩ := back_hit g5.hit g3 g1
  refine ⟨iu, a, g1, g2, g3, g4, ⟨y, g6⟩, fun h7 {f} h8 {e} h9 h10 => ?_⟩
  have hts : W.H.TcSync f f0 := ⟨by simp [Exec.tcBeforeFence, h8], by simp [Exec.tcAfterFence, h5], a, q, .inr (po h8 g6 (.inl (by omega))), g5.obs, by simp [Exec.blocks, Exec.acc?, h4, Op.blocks], po h4 h5 (.inl (by omega))⟩
  exact (tc_step h9 hts h10).path h6

/-- Before a lane gives the accumulator back it has waited, in the same round, until it was full, and has crossed both fences. -/
theorem back_open (TN : Sums W) (NC : Counted W.X) {y : Ev Loc} (h0 : W.H.ev a = .own s (s, i) 0 y) (hpc : W.pc s i ∈ backL) (hw : 8 ≤ wp s) :
    ∃ (jw : Nat) (q f : W.E) (fp : List Loc) (sm : Strength Rd) (cd : Cond) (v : Val), 3 ≤ i ∧ W.pc s jw = 3458 ∧ W.rnd s jw = W.rnd s i ∧ W.H.ev q = .own s (s, jw) 1 (.acc ⟨fp, .read sm (.wait cd) v⟩) ∧ W.H.ev f = .own s (s, i - 3) 0 (.fence .tcBefore) ∧ W.H.BasePath q f := by
  obtain ⟨⟨x, ad, q, ph, b, p0, pos, hh, l1⟩, l2, l3, l4⟩ := line2940
  obtain ⟨-, l5⟩ := lines_back _ hpc
  obtain ⟨jw, q, f0, fp, cd, v, h1, h2, h2', h3, h4, h5⟩ := open_own TN NC h0 l1 l2 ⟨l3, by decide⟩ l4 l5 ((by decide : ∀ q ∈ backL, q < tlen) _ hpc) (by rw [ep_K hw]; decide)
  obtain ⟨q1, q2, q3, q4, -⟩ := back_fence _ hpc
  have T := W.way s
  have hi := in_runs h0
  obtain ⟨g1, g2⟩ := T.stretch hi.le rfl (q4.trans (by decide))
  have g3 : ∀ m ≤ 3, W.pc s (i - m) = W.pc s i - m := fun m hm => g2 m (by have q2 : headOf (W.st s i).pc ≤ (W.st s i).pc - 3 := q2; have q3 : 3 < (W.st s i).pc := q3; omega)
  have h3i : 3 ≤ i := by have q2 : headOf (W.st s i).pc ≤ (W.st s i).pc - 3 := q2; have q3 : 3 < (W.st s i).pc := q3; omega
  have hge : 4911 ≤ W.pc s i := (by decide : ∀ q ∈ backL, 4911 ≤ q) _ hpc
  have hlt : jw + 1 < i - 3 := by
    by_contra hc
    have h6 := g3 (i - (jw + 1)) (by omega)
    rw [show i - (i - (jw + 1)) = jw + 1 by omega, h2'] at h6
    omega
  obtain ⟨f, hf⟩ : ∃ f, W.H.ev f = .own s (s, i - 3) 0 (.fence .tcBefore) := by
    split at q1
    · rename_i hln; exact fence_there h0 (by omega) ((congrArg line (g3 3 le_rfl)).trans hln)
    · cases q1
  refine ⟨jw, q, f, fp, _, cd, v, h3i, h2, h3, h4, hf, (to_after h4 h5 (by omega) (by simp [Exec.allocator, Exec.tcgen05, h4])).trans (CausalPo.base ⟨po h5 hf (.inl hlt), by simp [Exec.allocator, Exec.acc?, h5], .inl (by simp [Exec.tcgen05, h5, hf])⟩)⟩

/-- **The matrix unit's work of a round comes before that of a later round of the same accumulator**, by way of a lane of the epilogue. -/
theorem prod_prod (TN : Sums W) (NC : Counted W.X) {o0 o1 : AsyncOp} (h0 : W.H.ev i0 = .own t (t, i) 0 (.issue o0)) (hc : o0.committed = true) (hm : W.pc t i ∈ matLs) (hn : W.rnd t i = n + 1) (he : W.H.issueOf e = some i0) (ho : W.H.obj e = false) (hmem : ∃ l, W.H.In e l ∧ W.H.space l = .tmem)
    (h1 : W.H.ev i1 = .own t (t, j) 0 (.issue o1)) (hc1 : o1.tcgen05 = true) (hm1 : W.pc t j ∈ matLs) (hn1 : W.rnd t j = n' + 1) (hlt : n < n') (hs : n % 2 = n' % 2) : W.H.BaseCause e i1 := by
  obtain ⟨s, s1, s2, -⟩ := W.thread t.1.val 8 0 (W.set.cta t) (by decide) (by decide)
  have hl : ld s.1 = ld t.1 := by rw [s1]
  obtain ⟨ia, a, a1, a2, a3, a4, ⟨y, a5⟩, a6⟩ := load_told TN NC h1 hc1 hm1 hn1 (by omega) hl hlt hs
  obtain ⟨jw, q, f, fp, sm, cd, v, b1, b2, b3, b4, b5, b6⟩ := back_open TN NC a5 a3 (by omega)
  exact a6 b1 b5 ((prod_told TN h0 hc hm hn he ho b4 b2 (b3.trans a4) le_rfl rfl hl.symm).path b6) hmem
end World
/-- **What other parts show that the cells need**: the end's letter comes after all tasks'; two copies of scales of one step read each byte from one write; and what the matrix unit reads of a stage is a number. -/
structure Lent (W : World k C) : Prop where
  late : ∀ {c c' n n' y : Nat}, W.Posted c n 0 0 → W.Posted c' n' 0 y → y ≠ 0 → ld c = ld c' → n' < n
  one : ∀ {t : Thread k} {i i' : Nat} {e e' i0 i0' w w' : W.E} {b b' : Access Loc W.E .unit} {c o : Nat}, W.H.ev e = .unit i0 b → W.H.ev i0 = .own t (t, i) 0 (.issue (.tcCp true)) → W.H.ev e' = .unit i0' b' → W.H.ev i0' = .own t (t, i') 0 (.issue (.tcCp true)) →
    stp W t i = stp W t i' → 219136 ≤ o → o < 225280 → W.H.rf w (sm k c o) e → W.H.rf w' (sm k c o) e' → w = w'
  numb : ∀ {c o : Nat} {e w : W.E}, 219136 ≤ o → o < 228352 → W.H.rf w (sm k c o) e → ¬W.H.IsInit e → W.H.obj e = false → ∃ n, W.H.wv w = .num n
end Lachesis.MegaMoeEightGpus
