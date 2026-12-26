import Kernels.MegaMoeEightGpus.ProdG
import Kernels.MegaMoeEightGpus.ProdE

/-! # The sums in the cells

By induction on a round's products, four to a step: each takes the step's bytes and scales, and adds to what the product before it left. -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World Numerics

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C} {t : Thread k} {i j δ n q b s e r M R h Q : Nat} {own second : Bool} {i0 : W.E} {ax sx : Nat → Nat}

/-- The product's first `32 Q` terms. -/
def partSum (own : Bool) (w wScale x xScale : Nat → Nat) (Q : Nat) : Option Nat :=
  (List.range Q).foldlM (fun c q => dot (core (eltOf own)) blackwell [wScale q] [xScale q] ⟨(List.range 32).map fun j => w (32 * q + j), operand_length⟩ ⟨(List.range 32).map fun j => x (32 * q + j), operand_length⟩ c) 0
theorem partSum_succ (w wS x xS : Nat → Nat) (Q : Nat) : partSum own w wS x xS (Q + 1) = (partSum own w wS x xS Q).bind fun c => dot (core (eltOf own)) blackwell [wS Q] [xS Q] ⟨(List.range 32).map fun j => w (32 * Q + j), operand_length⟩ ⟨(List.range 32).map fun j => x (32 * Q + j), operand_length⟩ c := by
  unfold partSum
  rw [List.range_succ (n := Q), List.foldlM_append]
  refine congrArg _ (funext fun c => ?_)
  simp
theorem partSum_lt {w wS x xS : Nat → Nat} {c : Nat} : ∀ {Q}, partSum own w wS x xS Q = some c → c < 2 ^ 32
  | 0, h => by simp [partSum] at h; omega
  | Q + 1, h => by
    rw [partSum_succ] at h
    obtain ⟨c0, h1, h2⟩ := Option.bind_eq_some_iff.1 h
    exact dot_lt (partSum_lt h1) h2

/-- Number `z` of row `h` of the task's matrix, and the scale of its `c`th 32. -/
def entryAt (k : Job) (own second : Bool) (e h z : Nat) : Nat := if own then matByte k own second e h z else matByte k own second e h (z / 2) / 16 ^ (z % 2) % 16
def entryScale (k : Job) (own second : Bool) (e h c : Nat) : Nat := scaleAt k.S (tensor k.j k.r (matScaleOf own second)) (highOf second) (wideOf second) (if own then 0 else e) h c
/-- The sum over the first `32 Q` numbers of row `128 (2 s + h) + R` of the task's matrix and of the row at the task's place. -/
def rowSum (k : Job) (own second : Bool) (e s h R : Nat) (ax sx : Nat → Nat) (Q : Nat) : Option Nat :=
  partSum own (entryAt k own second e (128 * (2 * s + h) + R)) (entryScale k own second e (128 * (2 * s + h) + R)) ax sx Q

/-- Of a byte the two halves. -/
theorem part_half {v : Val} {p b x : Nat} (h : v.part 8 p = some x) (hb : b < 2) : v.part 4 (2 * p + b) = some (x / 16 ^ b % 16) := by
  cases v with
  | num n =>
    simp only [Val.part, bits, Option.some.injEq] at h ⊢
    subst h
    rw [show 4 * (2 * p + b) = 8 * p + 4 * b by ring, pow_add, ← Nat.div_div_eq_div_mul]
    generalize n / 2 ^ (8 * p) = a
    rcases (show b = 0 ∨ b = 1 by omega) with rfl | rfl <;> simp <;> omega
  | _ => cases h
theorem kind_own (own second : Bool) : decide (3 ≤ kindOf own second) = own ∧ kindOf own second ≠ 0 := by cases own <;> cases second <;> decide

namespace World
/-- **One product adds its 32 terms.** -/
theorem sum_step (F : Finished W) (Le : Lent W) (T : W.Task t n own second b s e r M ax sx) (h0 : W.H.ev i0 = .own t (t, i) 0 (.issue (.mma (192 * (n % 2)) (256, r16 r)))) (hx : (W.pc t i, δ, j) ∈ mulL) (hn : W.rnd t i = n + 1) (hQ : 4 * stp W t i + j = 4 * (begins W t.1 n + 1) + Q) (hh : h < 2) (hR : R < 128) {c0 S : Nat}
    (g1 : rowSum k own second e s h R ax sx Q = some c0) (g2 : rowSum k own second e s h R ax sx (Q + 1) = some S)
    (hacc : Q ≠ 0 → ∀ {f i1 : W.E} {fp : List Loc} {v : Val}, W.H.ev f = .unit i1 ⟨fp, .read .weak (.feed .acc) v⟩ → W.H.ev i1 = .own t (t, i) 0 (.issue (.mma (192 * (n % 2)) (256, r16 r))) → (∀ l ∈ fp, AccOf k (ld t.1 + h) n (r16 r) l) → fp[r16 r * R + M]? = some (k.own (.cell (ld t.1 + h) R (192 * (n % 2) + M))) → v.part 32 (r16 r * R + M) = some c0)
    {w i1 : W.E} {bb : Access Loc W.E .unit} {x : Ev Loc} {v x1 y1 : Nat} (hw : W.H.ev w = .unit i1 bb) (h1 : W.H.ev i1 = .own t (t, i) 0 x) (hop : bb.op = .write .weak v) (hl : k.own (.cell (ld t.1 + h) x1 y1) ∈ bb.fp) :
    (∃ m, W.H.wv w = .num m) ∧ (W.H.fp w)[r16 r * R + M]? = some (k.own (.cell (ld t.1 + h) R (192 * (n % 2) + M))) ∧ (W.H.wv w).part 32 (r16 r * R + M) = some S := by
  have TN := F.totals.toSums
  obtain ⟨h6, hrk, n', q, r', kd', own', a1, a2, a3, a5, -, -, a7, -, a8, a6⟩ := mul_ev F.runs TN h0 (by simp) hx
  obtain rfl : n' = n := by omega
  obtain rfl : r' = r := post_pair TN a5 T.rows rfl
  obtain rfl : kd' = kindOf own second := post_pair TN a7 T.job.1 rfl
  rw [(kind_own own second).1] at a8
  subst own'
  have hlt : ld t.1 = t.1.val := by unfold rk at hrk; unfold ld; omega
  have hj := (mul_lines.1 _ hx).2.2.2
  have hpm := (mul_lines.1 _ hx).1
  simp only at hj hpm
  obtain rfl : Q = 4 * q + j := by omega
  obtain ⟨acc, m, rs, u, V, rfl, hm, ⟨b0, b1, b2, b3, b4⟩, b5, b6, b7⟩ := a6 h hh
  have hm2 : 2 * m = r16 r' := by rw [hm]; unfold r16; omega
  have hr16 : 16 ≤ r16 r' ∧ r16 r' ≤ 192 := by have := T.high; have := T.low; unfold r16; omega
  have hMm : M < 2 * m := by rw [hm2]; exact T.col
  have hMd : M / m < 2 := Nat.div_lt_of_lt_mul (by omega)
  have hMr : M % m < m := Nat.mod_lt _ (by omega)
  have hMe : M / m * m + M % m = M := by rw [Nat.mul_comm]; exact Nat.div_add_mod _ _
  have hld : ld (ld t.1 + h) = ld t.1 := by unfold ld; omega
  have hmod : (ld t.1 + h) % 2 = h := by unfold ld; omega
  have hv5 : (begins W t.1 n' + q) % 6 < 6 := Nat.mod_lt _ (by decide)
  have hq56 : q < wideOf second / 128 := by rw [← T.steps]; exact a3
  obtain ⟨c1, c2⟩ := b7 hw h1 hop hl
  have hfpw := c2 R hR M hMm
  rw [hm2] at hfpw
  refine ⟨⟨V, c1⟩, hfpw, ?_⟩
  rw [c1, ← hm2]
  have g3 := g2
  unfold rowSum at g1 g3
  rw [partSum_succ, g1, Option.bind_some] at g3
  -- the matrix
  obtain ⟨A, d1, d2⟩ := b0
  obtain ⟨fA, iA, eA, oA⟩ := b5 d1
  have rA : W.H.rv fA = u 0 := by simp [Exec.rv, Exec.acc?, eA, Op.rv?]
  have SA := T.step (c := ld t.1 + h) eA oA h6 a2 a3 hld
  have hbA : begins W (ld (ld t.1 + h)) n' = begins W t.1 n' := by rw [hld, hlt]
  have xA : ∀ i < 32, (u 0).part (wideA own) (32 * R + i) = some (entryAt k own second e (128 * (2 * s + h) + R) (32 * (4 * q + j) + i)) := fun i hi => by
    cases own with
    | true =>
      have := weight_byte F SA hR (z := 32 * j + i) (by omega) (by simp) (32 * R + i) (unit_at_sm eA (by rw [hbA]; exact d2 R hR i hi))
      rw [rA, hmod] at this
      simp only [ite_true] at this
      rw [show 128 * q + (32 * j + i) = 32 * (4 * q + j) + i by omega] at this
      exact this
    | false =>
      have hz : (32 * j + posA false (i / 2)) % 16 < 8 ∧ 8 * ((32 * j + posA false (i / 2)) / 16) + (32 * j + posA false (i / 2)) % 16 = 16 * j + i / 2 := by simp only [posA, Bool.false_eq_true, ite_false]; omega
      have := weight_byte F SA hR (z := 32 * j + posA false (i / 2)) (by have := posA_lt false (i / 2) (by change i / 2 < 16; omega); omega) (fun _ => hz.1) (16 * R + i / 2) (unit_at_sm eA (by rw [hbA]; exact d2 R hR (i / 2) (by change i / 2 < 16; omega)))
      rw [rA, hmod, hz.2] at this
      simp only [Bool.false_eq_true, ite_false] at this
      have := part_half this (b := i % 2) (by omega)
      rw [show 2 * (16 * R + i / 2) + i % 2 = 32 * R + i by omega] at this
      rw [show wideA false = 4 from rfl, this]
      simp only [entryAt, Bool.false_eq_true, ite_false]
      rw [show (32 * (4 * q + j) + i) / 2 = 64 * q + (16 * j + i / 2) by omega, show (32 * (4 * q + j) + i) % 2 = i % 2 by omega]
  -- the row
  obtain ⟨B, d3, d4⟩ := b1 (M / m) hMd
  obtain ⟨fB, iB, eB, oB⟩ := b5 d3
  have rB : W.H.rv fB = u (1 + M / m) := by simp [Exec.rv, Exec.acc?, eB, Op.rv?]
  have hldB : ld (ld t.1 + M / m) = ld t.1 := by generalize M / m = z at hMd ⊢; unfold ld; omega
  have hmB : (ld t.1 + M / m) % 2 = M / m := by generalize M / m = z at hMd ⊢; unfold ld; omega
  have SB := T.step (c := ld t.1 + M / m) eB oB h6 a2 a3 hldB
  have hbB : begins W (ld (ld t.1 + M / m)) n' = begins W t.1 n' := by rw [hldB, hlt]
  have hhalf : (r' + 15) / 16 * 8 = m := by rw [hm]; unfold r16; omega
  have hterm : 32 * (4 * q + j) + 32 ≤ wideOf second := by have : wideOf second = 7168 ∨ wideOf second = 3072 := by cases second <;> simp [wideOf]
                                                           omega
  have xB : ∀ i < 32, (u (1 + M / m)).part 8 (32 * (M % m) + i) = some (ax (32 * (4 * q + j) + i)) := fun i hi => by
    have := token_byte F SB (m := M % m) (z := 32 * j + i) (v := ax (32 * (4 * q + j) + i)) (by rw [hhalf]; exact hMr) (by omega) (by
      rw [hhalf, hmB, show 192 * b + M / m * m + M % m = 192 * b + M by omega, show 128 * q + (32 * j + i) = 32 * (4 * q + j) + i by omega]
      exact T.num _ (by omega)) (32 * (M % m) + i) (unit_at_sm eB (by rw [hbB]; exact d4 _ hMr i hi))
    rwa [rB] at this
  -- the scales
  obtain ⟨A', d5, d6, d7⟩ := b3
  obtain ⟨fS, iS, eS, oS⟩ := b5 d5
  obtain ⟨wa, d8, d9⟩ := scale_got F.runs TN F.counted Le T eS oS hpm hn a2 a3 hh (by rw [← hm2]; exact d7) hR (d6 R hR) (val := fun z => entryScale k own second e (128 * (2 * s + h) + R) (4 * q + z)) (fun pc' p1 p2 p3 q0 S0 z hz => by
    have hcase : ∀ p ∈ cpLs, (p = 2216 ∨ p = 2315) ∨ ¬(p = 2216 ∨ p = 2315) := fun p _ => Classical.em _
    have hcol : (pc' = 2216 ∨ pc' = 2315) ∧ cpCol pc' r' = 392 := by
      rcases hcase _ p1 with h9 | h9
      · exact ⟨h9, by unfold cpCol; rw [ite_eq_left h9]⟩
      · exfalso; unfold cpCol at p2 p3; rw [ite_eq_right h9] at p2 p3; split_ifs at p2 p3 <;> omega
    have hidx : ∀ v b, cpIdx pc' v b = 12 + v := fun v b => by unfold cpIdx; rcases hcol.1 with rfl | rfl <;> rfl
    have := weight_scale F S0 hR hz
    rw [hbA, hmod, show 225280 + 512 * ((begins W t.1 n' + q) % 6) + 4 * MegaMoeEightGpus.turn R + z = 219136 + 512 * cpIdx pc' ((begins W t.1 n' + q) % 6) (decide (128 < r16 r')) + 4 * (4 * (R % 32) + (392 + R / 32 - cpCol pc' r')) + z by rw [hidx, hcol.2]; unfold MegaMoeEightGpus.turn; omega] at this
    exact this)
  obtain ⟨B', d10, d11, d12⟩ := b4
  obtain ⟨fT, iT, eT, oT⟩ := b5 d10
  have hM240 : M < 192 := by omega
  obtain ⟨wb, d13, d14⟩ := scale_got F.runs TN F.counted Le T eT oT hpm hn a2 a3 hh (by rw [← hm2]; exact d12) (x := 32 * (R / 32) + M % 32) (by omega) (d11 (R / 32) (by omega) M hMm) (val := fun z => sx (4 * q + z)) (fun pc' p1 p2 p3 q0 S0 z hz => by
    have hM128 : ¬128 < r16 r' → M < 128 := fun h => by have := T.col; omega
    have hcase : ∀ p ∈ cpLs, (p = 2216 ∨ p = 2315) ∨ (p = 2207 ∨ p = 2306) ∧ ¬(p = 2216 ∨ p = 2315) ∨ (p = 2201 ∨ p = 2300) ∧ ¬(p = 2207 ∨ p = 2306) ∧ ¬(p = 2216 ∨ p = 2315) := by decide
    have := token_scale F S0 hM240 hz (T.scale (4 * q + z) (by omega))
    rw [hbA, show 219136 + 1024 * ((begins W t.1 n' + q) % 6) + 4 * MegaMoeEightGpus.turn M + z = 219136 + 512 * cpIdx pc' ((begins W t.1 n' + q) % 6) (decide (128 < r16 r')) + 4 * (4 * ((32 * (R / 32) + M % 32) % 32) + (384 + M / 32 - cpCol pc' r')) + z by
      rcases hcase _ p1 with h9 | ⟨h9, h10⟩ | ⟨h9, h10, h11⟩
      · exfalso; unfold cpCol at p2; rw [ite_eq_left h9] at p2; omega
      · unfold cpCol at p2 p3 ⊢
        rw [ite_eq_right h10, ite_eq_left h9] at p2 p3 ⊢
        by_cases h12 : 128 < r16 r'
        · have hidx : ∀ v, cpIdx pc' v true = 2 * v + 1 := fun v => by rcases h9 with rfl | rfl <;> rfl
          rw [ite_eq_left h12] at p2 p3 ⊢
          rw [decide_eq_true h12, hidx]; unfold MegaMoeEightGpus.turn; omega
        · have hidx : ∀ v, cpIdx pc' v false = 2 * v := fun v => by rcases h9 with rfl | rfl <;> rfl
          have := hM128 h12
          rw [ite_eq_right h12] at p2 p3 ⊢
          rw [decide_eq_false h12, hidx]; unfold MegaMoeEightGpus.turn; omega
      · have hidx : ∀ v b, cpIdx pc' v b = 2 * v := fun v b => by rcases h9 with rfl | rfl <;> cases b <;> rfl
        unfold cpCol at p2 p3 ⊢
        rw [ite_eq_right h11, ite_eq_right h10] at p2 p3 ⊢
        rw [hidx]; unfold MegaMoeEightGpus.turn; omega] at this
    exact this)
  -- the sum
  refine b6 hR hMm xA xB ?_ d8 d13 (partSum_lt g1) ?_
  · by_cases hQ0 : 4 * q + j = 0
    · rw [ite_eq_right (by rw [decide_eq_true_eq]; exact not_not.2 hQ0)]
      rw [hQ0] at g1; simp [partSum] at g1; rw [g1]
    · rw [ite_eq_left (decide_eq_true hQ0)]
      obtain ⟨D, e1, e2, e3⟩ := b2 (decide_eq_true hQ0)
      obtain ⟨fD, iD, eD, oD⟩ := b5 e1
      rw [hm2]
      exact hacc hQ0 eD oD (fun l hl => by obtain ⟨x, hx, y, hy, rfl⟩ := e3 l hl; exact ⟨x, hx, y, by rw [← hm2]; exact hy, rfl⟩) (by rw [← hm2]; exact e2 R hR M hMm)
  · rw [d9 j hj, d14 j hj]; exact g3

/-- **What each product leaves**, in the cell of a row of the matrix and of a row of the tile: the sum up to its quarter of its step. -/
theorem sums (F : Finished W) (Le : Lent W) (T : W.Task t n own second b s e r M ax sx) (hh : h < 2) (hR : R < 128) : ∀ (Q : Nat) {i δ j : Nat} {w i1 : W.E} {bb : Access Loc W.E .unit} {v x1 y1 S : Nat}, (W.pc t i, δ, j) ∈ mulL → W.rnd t i = n + 1 → 4 * stp W t i + j = 4 * (begins W t.1 n + 1) + Q →
    W.H.ev w = .unit i1 bb → W.H.ev i1 = .own t (t, i) 0 (.issue (.mma (192 * (n % 2)) (256, r16 r))) → bb.op = .write .weak v → k.own (.cell (ld t.1 + h) x1 y1) ∈ bb.fp → rowSum k own second e s h R ax sx (Q + 1) = some S →
    (∃ m, W.H.wv w = .num m) ∧ (W.H.fp w)[r16 r * R + M]? = some (k.own (.cell (ld t.1 + h) R (192 * (n % 2) + M))) ∧ (W.H.wv w).part 32 (r16 r * R + M) = some S := by
  intro Q
  induction Q with
  | zero =>
    intro i δ j w i1 bb v x1 y1 S hx hn hQ hw h1 hop hl hS
    exact sum_step F Le T h1 hx hn hQ hh hR (c0 := 0) (by simp [rowSum, partSum]) hS (fun h => (h rfl).elim) hw h1 hop hl
  | succ Q ih =>
    intro i δ j w i1 bb v x1 y1 S hx hn hQ hw h1 hop hl hS
    obtain ⟨c0, g1⟩ : ∃ c0, rowSum k own second e s h R ax sx (Q + 1) = some c0 := by
      unfold rowSum at hS ⊢
      rw [partSum_succ] at hS
      obtain ⟨c0, h9, -⟩ := Option.bind_eq_some_iff.1 hS
      exact ⟨c0, h9⟩
    refine sum_step F Le T h1 hx hn hQ hh hR g1 hS (fun _ {f i2 fp v'} hf h2 hfp hpos => ?_) hw h1 hop hl
    have TN := F.totals.toSums
    have hi := in_runs h1
    have hp := past_of h1
    have hpm := (mul_lines.1 _ hx).1
    have hld : ld t.1 = ld (ld t.1 + h) := by unfold ld; omega
    have hrd : W.H.Reads f := by simp [Exec.Reads, Exec.acc?, hf, Op.reads]
    have hrv : W.H.rv f = v' := by simp [Exec.rv, Exec.acc?, hf, Op.rv?]
    have hff : W.H.fp f = fp := cells_fp hf fun l hl => by obtain ⟨x, -, y, -, e⟩ := hfp l hl; exact ⟨_, _, _, e⟩
    have h0 : W.pc t i = 2223 → W.ρ t i 129441 ≠ 0 := fun hpc => by
      obtain ⟨n1, x, _, k1, k2, -, -, -, k3, -⟩ := mat_step hi hp (List.mem_append_left _ hpm)
      have hj0 : j = 0 := (by decide : ∀ x ∈ mulL, x.1 = 2223 → x.2.2 = 0) _ hx hpc
      obtain rfl : n1 = n := by omega
      rw [ite_eq_left (by omega)] at k2
      omega
    obtain ⟨i'', δ'', j'', m1, m2, m3, m4, m5⟩ := prev_mul TN F.counted hi hp hx hn (by omega)
    -- whatever it takes of a cell is of the product before
    have from_ : ∀ {w' : W.E} {l : Loc}, W.H.rf w' l f → (∃ m, W.H.wv w' = .num m) ∧ (W.H.fp w')[r16 r * R + M]? = some (k.own (.cell (ld t.1 + h) R (192 * (n % 2) + M))) ∧ (W.H.wv w').part 32 (r16 r * R + M) = some c0 := fun {w' l} hrf => by
      have hin := (W.ha.wf.rf_wf _ _ _ hrf).2.2.2
      rw [Exec.In, hff] at hin
      obtain ⟨x, hx1, y, hy1, rfl⟩ := hfp _ hin
      obtain ⟨i', i3, b', m, n1, n2, n3, n4, n5, n6, n7, n8⟩ := acc_from F.runs TN F.counted Le ⟨⟨_, hf, hin, rfl⟩, h2, rfl, List.mem_append_left _ hpm, hn, hld⟩ hf rfl hpm h0 T.rows ⟨x, hx1, y, hy1, rfl⟩ hrf
      have hpm'' := (mul_lines.1 _ m2).1
      obtain rfl : i' = i'' := by
        rcases Nat.lt_trichotomy i' i'' with h9 | h9 | h9
        · exact (n4 _ h9 m1 hpm'').elim
        · exact h9
        · exact (m5 _ h9 n1 n2).elim
      exact ih m2 m3 (by omega) n6 n5 n7 ((n8 _).2 ⟨x, hx1, y, hy1, rfl⟩) g1
    obtain ⟨w', hrf⟩ := W.ha.wf.rf_total f _ hrd (show W.H.In f _ by rw [Exec.In, hff]; exact List.mem_of_getElem? hpos)
    obtain ⟨-, o1, o2⟩ := from_ hrf
    have := got (q := r16 r * R + M) hrd (fun w'' l hrf' => by obtain ⟨⟨m, hm⟩, -⟩ := from_ hrf'; rw [hm]; rfl) hrf o1 (by rw [cell_bits]; exact o2) (by rw [hff]; exact hpos)
    rwa [cell_bits, hrv] at this
end World
end Lachesis.MegaMoeEightGpus
