import Kernels.MegaMoeEightGpus.ProdD
import Kernels.MegaMoeEightGpus.ProdE
import Kernels.MegaMoeEightGpus.ProdF
import Kernels.MegaMoeEightGpus.CellsFrom
import Kernels.MegaMoeEightGpus.DataTake

/-! # What a product takes as scales -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World Numerics

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C} {t : Thread k} {i j δ n q b s e r M h : Nat} {own second : Bool} {i0 : W.E} {ax sx : Nat → Nat}

namespace World
/-- **A row's part in a task**: the pair's task of round `n`, for block `b` of rows, slice `s` and expert `e`, and the row at place `240 b + M`, whose numbers and scales stand in the buffer. -/
structure Task (W : World k C) (t : Thread k) (n : Nat) (own second : Bool) (b s e r M : Nat) (ax sx : Nat → Nat) : Prop where
  job : W.Tasked t.1 n (kindOf own second) b s
  expert : W.Posted t.1 n 1 e
  rows : W.Posted t.1 n 5 r
  low : 1 ≤ r
  high : r ≤ 192
  steps : lenAt W t.1 n = wideOf second / 128
  col : M < r16 r
  num : ∀ z < wideOf second, W.Lies (buf k ((fieldOf own).off second + wideOf second * (192 * b + M) + z)) (ax z)
  scale : ∀ c < wideOf second / 32, W.Lies (buf k ((fieldOf own).scaleAt ((fieldOf own).scaleOff second) (192 * b + M) c)) (sx c)

theorem Task.step (T : W.Task t n own second b s e r M ax sx) {f i1 : W.E} {a : Access Loc W.E .unit} {y : Ev Loc} {c : Nat} (h : W.H.ev f = .unit i1 a) (h1 : W.H.ev i1 = .own t (t, i) 0 y) (hw : wp t = 6) (hs : stp W t i = begins W t.1 n + q + 1) (hq : q < lenAt W t.1 n) (hc : ld c = ld t.1) : W.Step f c n q own second b s e r :=
  ⟨⟨i1, t, i, 0, y, a, h1, h, hw, hs, hc, T.job, T.expert, T.rows⟩, by rw [← T.steps]; exact hq⟩

/-- The numbers of a copy's line: the rows, and the stage. -/
theorem cp_nums (TN : Sums W) (hP : W.Posted t.1 n 5 r) (hx : (W.pc t i, δ) ∈ cpD) (hi : i < (W.runs t).length) (hp : W.Past t i) (hn : W.rnd t i = n + 1) (hs : stp W t i = begins W t.1 n + q + 1) : wp t = 6 ∧ W.ρ t i 16972 = r ∧ (W.ρ t i 129442 + δ) % 6 = (begins W t.1 n + q) % 6 := by
  obtain ⟨-, -, hw, hrk⟩ := mat_at hi hp (cpD_ok.1 _ hx).1
  obtain ⟨n', m1, m2, -⟩ := mat_rows TN hw hrk hi.le hp ((by decide : ∀ x ∈ cpD, 2110 ≤ x.1 ∧ x.1 < 2377) _ hx)
  obtain ⟨n2, g, s1, s2, -, s4⟩ := take_step (cpD_ok.1 _ hx).1 hi hp hw hrk
  obtain rfl : n' = n := by omega
  exact ⟨hw, post_pair TN m2 hP rfl, by rw [s4, show g = begins W t.1 n' + q by omega]⟩

/-- **A scale that a product takes** is a word of the step's stage. -/
theorem scale_got (hX : k.prog.Executes W.X.all W.H) (TN : Sums W) (NC : Counted W.X) (Le : Lent W) (T : W.Task t n own second b s e r M ax sx) {f i1 : W.E} {fp : List Loc} {v : Val} (hf : W.H.ev f = .unit i1 ⟨fp, .read .weak (.feed .tmem) v⟩) (h1 : W.H.ev i1 = .own t (t, i) 0 (.issue (.mma (192 * (n % 2)) (256, r16 r)))) (hpc : W.pc t i ∈ mmaLs) (hn : W.rnd t i = n + 1) (hs : stp W t i = begins W t.1 n + q + 1) (hq : q < lenAt W t.1 n)
    (hh : h < 2) (hall : ∀ l ∈ fp, ∃ a ∈ scA ++ scB (r16 r), l = k.own (.cell (ld t.1 + h) (a / 2 ^ 16) (a % 2 ^ 16))) {p x y : Nat} (hx : x < 128) (hp : fp[p]? = some (k.own (.cell (ld t.1 + h) x y))) {val : Nat → Nat}
    (hF : ∀ pc' ∈ cpLs, cpCol pc' r ≤ y → y < cpCol pc' r + 4 → ∀ q0, W.Step q0 (ld t.1 + h) n q own second b s e r → ∀ z < 4, W.Finds q0 (sm k (ld t.1 + h) (219136 + 512 * cpIdx pc' ((begins W t.1 n + q) % 6) (decide (128 < r16 r)) + 4 * (4 * (x % 32) + (y - cpCol pc' r)) + z)) (val z)) :
    ∃ wa, v.part 32 p = some wa ∧ ∀ z < 4, bits wa (8 * z) 8 = val z := by
  have hr16 : r16 r ≤ 192 := by have := T.high; unfold r16; omega
  have hld : ld t.1 = ld (ld t.1 + h) := by unfold ld; omega
  have hrd : W.H.Reads f := by simp [Exec.Reads, Exec.acc?, hf, Op.reads]
  have hrv : W.H.rv f = v := by simp [Exec.rv, Exec.acc?, hf, Op.rv?]
  have hfp : W.H.fp f = fp := cells_fp hf fun l hl => by obtain ⟨a, -, e⟩ := hall l hl; exact ⟨_, _, _, e⟩
  have from_ : ∀ {w : W.E} {x y : Nat}, x < 128 → (∃ a ∈ scA ++ scB (r16 r), x = a / 2 ^ 16 ∧ y = a % 2 ^ 16) → W.H.rf w (k.own (.cell (ld t.1 + h) x y)) f → ∃ (i' : Nat) (i1 q0 : W.E), i' < i ∧ W.pc t i' ∈ cpLs ∧ W.rnd t i' = n + 1 ∧ stp W t i' = stp W t i ∧ W.H.ev i1 = .own t (t, i') 0 (.issue (.tcCp true)) ∧ W.H.ev w = .unit i1 ⟨cpCells k (ld t.1 + h) (x / 32) (cpCol (W.pc t i') r), .copy q0⟩ ∧ cpCol (W.pc t i') r ≤ y ∧ y < cpCol (W.pc t i') r + 4 := fun {w x y} hx ha hrf =>
    scale_from hX TN NC Le ⟨⟨_, hf, by have := (W.ha.wf.rf_wf _ _ _ hrf).2.2.2; rwa [Exec.In, hfp] at this, rfl⟩, h1, rfl, List.mem_append_left _ hpc, hn, hld⟩ hf rfl hpc T.rows ha hr16 hx hrf
  have hsc : ∀ a ∈ scA ++ scB (r16 r), a / 2 ^ 16 < 128 := fun a ha => by
    rcases List.mem_append.1 ha with ha | ha
    · exact (scA_at a ha).1
    · exact (scB_at a (scB_sub hr16 a ha)).1
  have hin : W.H.In f (k.own (.cell (ld t.1 + h) x y)) := by rw [Exec.In, hfp]; exact List.mem_of_getElem? hp
  obtain ⟨w, hrf⟩ := W.ha.wf.rf_total f _ hrd hin
  obtain ⟨a, ha, he⟩ := hall _ (List.mem_of_getElem? hp)
  have he := (Prod.mk.inj he).2
  injection he with _ e1 e2
  obtain ⟨i', i1', q0, g1, g2, g3, g4, g5, g6, g7, g8⟩ := from_ hx ⟨a, ha, e1, e2⟩ hrf
  have hi' := in_runs g5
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
    obtain ⟨m, hm⟩ := scales_num TN Le c6 (by have := hsc _ ha'; omega) c5 c2
    rw [hm]; rfl
end World
end Lachesis.MegaMoeEightGpus
