import Kernels.MegaMoe.ProdD
import Kernels.MegaMoe.ProdE
import Kernels.MegaMoe.ProdF
import Kernels.MegaMoe.CellsFrom
import Kernels.MegaMoe.Fill

/-! # What a product takes as scales -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World Numerics

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C} {N : Nat → Nat} {t : Thread k} {i j δ n q kd b s e r M h : Nat} {i0 : W.E} {ax sx : Nat → Nat}

namespace World
/-- **A row's part in a task**: the pair's task of round `n`, for block `b` of rows, slice `s` and expert `e`, and the row at place `240 b + M`, whose numbers and scales stand in the buffer. -/
structure Task (W : World k d C) (t : Thread k) (n kd b s e r M : Nat) (ax sx : Nat → Nat) : Prop where
  job : W.Job t.1 n kd b s
  kind : kd ≠ 0
  expert : Posted W t.1 n 1 e
  rows : Posted W t.1 n 5 r
  low : 1 ≤ r
  high : r ≤ 240
  col : M < r16 r
  num : ∀ z < 2048, W.Wrote (MegaMoe.buf ((if kd = 1 then 192314112 else 246465792) + 2048 * (240 * b + M) + z)) (ax z)
  scale : ∀ c < 64, W.Wrote (MegaMoe.buf (scaleAt (if kd = 1 then 235567872 else 289719552) (240 * b + M) c)) (sx c)

theorem Task.step (T : W.Task t n kd b s e r M ax sx) {f i1 : W.E} {a : Access Loc W.E .unit} {y : Ev Loc} {c : Nat} (h : W.H.ev f = .unit i1 a) (h1 : W.H.ev i1 = .own t (t, i) 0 y) (hw : wp t = 6) (hs : stp W t i = 16 * n + q + 1) (hq : q < 16) (hc : ld c = ld t.1) : W.Step f c n q kd b s e :=
  ⟨⟨i1, t, i, 0, y, a, h1, h, hw, hs, hc, T.job, T.expert⟩, hq, T.kind⟩

/-- The numbers of a copy's line: the rows, and the stage. -/
theorem cp_nums (TN : Totals W N) (hP : Posted W t.1 n 5 r) (hx : (W.pc t i, δ) ∈ cpD) (hi : i < (W.runs t).length) (hp : W.Past t i) (hn : W.rnd t i = n + 1) (hs : stp W t i = 16 * n + q + 1) : wp t = 6 ∧ W.ρ t i 16708 = r ∧ (W.ρ t i 132000 + δ) % 5 = (16 * n + q) % 5 := by
  obtain ⟨-, hw, hrk, -⟩ := mat_at hi hp (cpD_ok.1 _ hx).1
  obtain ⟨n', m1, m2, m3⟩ := take_rows TN hi hp ((by decide : ∀ x ∈ cpD, 2077 ≤ x.1 ∧ x.1 < 2331) _ hx)
  obtain ⟨g, s1, s2, -⟩ := take_step TN (cpD_ok.1 _ hx).1 hi hp hw hrk
  obtain rfl : n' = n := by omega
  exact ⟨hw, post_pair m2 hP rfl, by rw [s2, show g = 16 * n' + q by omega]⟩

/-- **What a copy of scales writes is a number.** -/
theorem copy_is (TN : Totals W N) (T : W.Task t n kd b s e r M ax sx) {w q0 i1 : W.E} {c x h : Nat} (hx : x < 128) (hc : ld c = ld t.1) (hpc : W.pc t i ∈ cpLs) (hn : W.rnd t i = n + 1) (hs : stp W t i = 16 * n + q + 1) (hq : q < 16) (h1 : W.H.ev i1 = .own t (t, i) 0 (.issue (.tcCp true))) (hw : W.H.ev w = .unit i1 ⟨cpCells c (x / 32) h, .copy q0⟩) : ∃ m, W.H.wv w = .num m := by
  have hi := ev_lt h1
  have hp := past_of h1
  obtain ⟨δ, hx'⟩ := cpD_ok.2 _ hpc
  obtain ⟨h6, e1, e2⟩ := cp_nums TN T.rows hx' hi hp hn hs
  obtain ⟨L, u, tq, a1, a2, a3⟩ := scales_src TN hw (by omega) h1 hpc
  rw [cp_place hi hp hx' a2 ⟨by rw [e1]; exact T.low, by rw [e1]; exact T.high⟩, e2] at a3
  have hm : (16 * n + q) % 5 < 5 := Nat.mod_lt _ (by decide)
  have hst : ∃ idx < 15, ∃ j ∈ [4, 6], cpIdx (W.pc t i) ((16 * n + q) % 5) (decide (128 < r16 (W.ρ t i 16708))) = idx ∧ stOff j ((16 * n + q) % 5) ≤ 196608 + 512 * idx + 4 * 0 + 0 ∧ 196608 + 512 * idx + 4 * 0 + 0 < stOff j ((16 * n + q) % 5) + stLen j := by
    unfold cpIdx
    generalize (16 * n + q) % 5 = v at hm ⊢
    cases (Nat.beq (W.pc t i) 2170 || Nat.beq (W.pc t i) 2269) <;> cases (decide (128 < r16 (W.ρ t i 16708)) && (Nat.beq (W.pc t i) 2161 || Nat.beq (W.pc t i) 2260)) <;> simp only [Bool.cond_true, Bool.cond_false]
    · exact ⟨_, by omega, 4, by decide, rfl, by change 196608 + 1024 * v ≤ _; omega, by change _ < 196608 + 1024 * v + 1024; omega⟩
    · exact ⟨_, by omega, 4, by decide, rfl, by change 196608 + 1024 * v ≤ _; omega, by change _ < 196608 + 1024 * v + 1024; omega⟩
    · exact ⟨_, by omega, 6, by decide, rfl, by change 201728 + 512 * v ≤ _; omega, by change _ < 201728 + 512 * v + 512; omega⟩
    · exact ⟨_, by omega, 6, by decide, rfl, by change 201728 + 512 * v ≤ _; omega, by change _ < 201728 + 512 * v + 512; omega⟩
  obtain ⟨idx, b1, j, b2, b3, b4, b5⟩ := hst
  rw [b3] at a3
  have hw0 := words_fp W.set a3 b1 (by unfold ld at hc ⊢; omega) 0 (by decide) 0 (by decide)
  obtain ⟨_, _, _, _, _, _, _, -, -, -, ⟨m, hm⟩, -⟩ := step_fill TN (r := q0) (T.step (c := c) a1 h1 h6 hs hq hc) (j := j) ((by decide : ∀ j ∈ [4, 6], 3 ≤ j ∧ j ≤ 6) _ b2) b4 b5 (p := 4 * 0 + 0) (by simp only [Exec.fp, a1]; rw [hw0, show ld t.1 + (c - ld t.1) = c by unfold ld at hc ⊢; omega])
  exact ⟨m, by simpa [Exec.wv, Exec.acc?, hw] using hm⟩

/-- **A scale that a product takes** is a word of the step's stage. -/
theorem scale_got (TN : Totals W N) (T : W.Task t n kd b s e r M ax sx) {f i1 : W.E} {fp : List Loc} {v : Val} (hf : W.H.ev f = .unit i1 ⟨fp, .read .weak (.feed .tmem) v⟩) (h1 : W.H.ev i1 = .own t (t, i) 0 (.issue (.mma (240 * (n % 2)) (256, r16 r)))) (hpc : W.pc t i ∈ mmaLs) (hn : W.rnd t i = n + 1) (hs : stp W t i = 16 * n + q + 1) (hq : q < 16)
    (hh : h < 2) (hall : ∀ l ∈ fp, ∃ a ∈ scA ++ scB (r16 r), l = .cell (ld t.1 + h) (a / 2 ^ 16) (a % 2 ^ 16)) {p x y : Nat} (hx : x < 128) (hp : fp[p]? = some (.cell (ld t.1 + h) x y)) {val : Nat → Nat}
    (hF : ∀ pc' ∈ cpLs, cpCol pc' r ≤ y → y < cpCol pc' r + 4 → ∀ q0, W.Step q0 (ld t.1 + h) n q kd b s e → ∀ z < 4, W.Finds q0 (sm (ld t.1 + h) (196608 + 512 * cpIdx pc' ((16 * n + q) % 5) (decide (128 < r16 r)) + 4 * (4 * (x % 32) + (y - cpCol pc' r)) + z)) (val z)) :
    ∃ wa, v.part 32 p = some wa ∧ ∀ z < 4, bits wa (8 * z) 8 = val z := by
  have hr16 : r16 r ≤ 240 := by have := T.high; unfold r16; omega
  have hld : ld t.1 = ld (ld t.1 + h) := by unfold ld; omega
  have hrd : W.H.Reads f := by simp [Exec.Reads, Exec.acc?, hf, Op.reads]
  have hrv : W.H.rv f = v := by simp [Exec.rv, Exec.acc?, hf, Op.rv?]
  have hfp : W.H.fp f = fp := by simp only [Exec.fp, hf]
  have from_ : ∀ {w : W.E} {x y : Nat}, x < 128 → (∃ a ∈ scA ++ scB (r16 r), x = a / 2 ^ 16 ∧ y = a % 2 ^ 16) → W.H.rf w (.cell (ld t.1 + h) x y) f → ∃ (i' : Nat) (i1 q0 : W.E), i' < i ∧ W.pc t i' ∈ cpLs ∧ W.rnd t i' = n + 1 ∧ stp W t i' = stp W t i ∧ W.H.ev i1 = .own t (t, i') 0 (.issue (.tcCp true)) ∧ W.H.ev w = .unit i1 ⟨cpCells (ld t.1 + h) (x / 32) (cpCol (W.pc t i') r), .copy q0⟩ ∧ cpCol (W.pc t i') r ≤ y ∧ y < cpCol (W.pc t i') r + 4 := fun {w x y} hx ha hrf =>
    scale_from TN ⟨⟨_, hf, by have := (W.ha.wf.rf_wf _ _ _ hrf).2.2.2; rwa [Exec.In, hfp] at this, rfl⟩, h1, rfl, List.mem_append_left _ hpc, hn, hld⟩ hf rfl hpc T.rows ha hr16 hx hrf
  have hsc : ∀ a ∈ scA ++ scB (r16 r), a / 2 ^ 16 < 128 := fun a ha => by
    rcases List.mem_append.1 ha with ha | ha
    · exact (scA_at a ha).1
    · exact (scB_at a (scB_sub hr16 a ha)).1
  have hin : W.H.In f (.cell (ld t.1 + h) x y) := by rw [Exec.In, hfp]; exact List.mem_of_getElem? hp
  obtain ⟨w, hrf⟩ := W.ha.wf.rf_total f _ hrd hin
  obtain ⟨a, ha, he⟩ := hall _ (List.mem_of_getElem? hp)
  injection he with _ e1 e2
  obtain ⟨i', i1', q0, g1, g2, g3, g4, g5, g6, g7, g8⟩ := from_ hx ⟨a, ha, e1, e2⟩ hrf
  have hi' := ev_lt g5
  have hp' := past_of g5
  obtain ⟨δ, hx'⟩ := cpD_ok.2 _ g2
  obtain ⟨h6, k1, k2⟩ := cp_nums TN T.rows hx' hi' hp' g3 (g4.trans hs)
  obtain ⟨L, u, tq, a1, -, -⟩ := scales_src TN g6 (by omega) g5 g2
  obtain ⟨p', wa, b1, b2, b3⟩ := scale_word TN g6 g5 hx' hx (by rw [← hld]) (v := y - cpCol (W.pc t i') r) (by omega) (val := val) (by
    rw [k1, k2]
    exact hF _ g2 g7 g8 q0 (T.step a1 g5 h6 (g4.trans hs) hq hld.symm))
  rw [show cpCol (W.pc t i') r + (y - cpCol (W.pc t i') r) = y by omega] at b1
  refine ⟨wa, ?_, b3⟩
  have := got (q := p) hrd (fun w' l' hrf' => ?_) hrf b1 (by rw [cell_bits]; exact b2) (by rw [hfp]; exact hp)
  · rwa [cell_bits, hrv] at this
  · have hl' := (W.ha.wf.rf_wf _ _ _ hrf').2.2.2
    rw [Exec.In, hfp] at hl'
    obtain ⟨a', ha', rfl⟩ := hall _ hl'
    obtain ⟨i2, i3, q1, -, c2, c3, c4, c5, c6, -, -⟩ := from_ (hsc _ ha') ⟨a', ha', rfl, rfl⟩ hrf'
    obtain ⟨m, hm⟩ := copy_is TN T (hsc _ ha') hld.symm c2 c3 (c4.trans hs) hq c5 c6
    rw [hm]; rfl
end World
end Lachesis.MegaMoe
#print axioms Lachesis.MegaMoe.World.scale_got
