import Kernels.MegaMhc.Reckon
import Kernels.MegaMhc.LegsM

/-! # What Mix reckons for a token

`MixRun.numbers`: the 32 lanes' numbers, over a token's body, its further passes and its end, are related as `Affine`, `Sigmoid` and `Scaling.Sinkhorn` say. -/

namespace Lachesis.MegaMhc
open Front Flow
open Lachesis.Float (Arith)

/-! ## The legs -/

/-- The legs of a token's body, by lanes; `o`: there is one pass. -/
noncomputable def mixBody (o : Bool) (l : Nat) : Log :=
  bif Nat.blt l 4 then bif o then legMB01 else legMB0 else bif Nat.blt l 8 then bif o then legMB11 else legMB1
  else bif Nat.blt l 20 then bif o then legMB21 else legMB2 else bif Nat.blt l 24 then bif o then legMB31 else legMB3 else bif o then legMB41 else legMB4
noncomputable def mixPass (o : Bool) (_ : Nat) : Log := bif o then legMPL else legMP
/-- The end; `z`: of the last token. -/
noncomputable def mixEnd (z : Bool) (l : Nat) : Log := bif Nat.blt l 24 then bif z then legMEL else legME else bif z then legMEhL else legMEh
/-- The `k`-th leg of a token of `n` passes. -/
noncomputable def mixLeg (n : Nat) (z : Bool) (k : Nat) : Nat → Log :=
  if k = 0 then mixBody (n == 1) else if k = n then mixEnd z else mixPass (k + 1 == n)

/-- The lanes' numbers over a token: leg after leg, with what the leg before left, and the words loaded. `sq` and `parts` are the partial sums of the squares and of an output's products. -/
structure MixRun (a : RowInput) (z : Bool) (sq : Nat → Nat) (parts : Nat → Nat → Nat) (ρ : Nat → Nat → Valuation) : Prop where
  iters : 1 ≤ a.iters
  runs : ∀ k ≤ a.iters, Runs (mixLeg a.iters z k) (ρ k)
  held : ∀ k ≤ a.iters, ∀ l < 32, ρ k l 210 = a.hcNormEps ∧ ρ k l 211 = a.preEps ∧ ρ k l 212 = a.postScale ∧ ρ k l 213 = a.sinkhornEps
  next : ∀ k < a.iters, ∀ l < 32, ∀ i < 2, ∀ t, (mixLeg a.iters z k l).bank.get (freeM.getD i 0) = some t → ρ (k + 1) l (100 + i) = t.eval (ρ k l)
  squares : ∀ l < 20, ρ 0 l ((mixLeg a.iters z 0 l).at 3751 0 0) = sq l
  products : ∀ l < 24, ∀ s < 20, ρ 0 l ((mixLeg a.iters z 0 l).at (3770 + 2 * s) 0 0) = parts l s
  scale : ∀ l < 24, ρ 0 l ((mixLeg a.iters z 0 l).at 3817 0 0) = a.scales (min (l / 4) 2)
  base : ∀ l < 24, ρ 0 l ((mixLeg a.iters z 0 l).at 3818 0 0) = a.bases l

/-- The word that lane `l` stores. -/
noncomputable def mixWord (n : Nat) (z : Bool) (ρ : Nat → Nat → Valuation) (l : Nat) : Nat := ((mixEnd z l).arg 3881 0 1).eval (ρ n l)

/-! ## The checks -/

set_option maxRecDepth 100000

abbrev laneOf (i j : Nat) : Nat := 8 + 4 * i + j

/-- A scaling at the lines from `pc` on, of the weights `x`: the exchanges `m` and `m'`, epsilon and the sums, the reciprocal, the weight times it. -/
noncomputable def scales (P : Nat → Log) (e : Nat → Nat) (m m' pc : Nat) (x : Nat → Term) (j : Nat) : Bool :=
  let l := e j
  flies P e 4 .add [(m, pc), (m', pc + 2)] 0 x 0 j && flies P e 4 .add [(m, pc), (m', pc + 2)] 0 x 1 j &&
  (P l).alu none (pc + 4) 0 (one .add) [.var 213, (P l).out (pc + 3) 0] && (P l).approx none (pc + 5) 0 .rcp true [(P l).out (pc + 4) 0] &&
  (P l).alu none (pc + 6) 0 (one .mul) [x l, (P l).out (pc + 5) 0]

/-- The first scaling of a row. -/
noncomputable def starts (P : Nat → Log) (e : Nat → Nat) (j : Nat) : Bool :=
  let l := e j
  let x := fun l => (P l).out 3819 0
  let y := fun l => (P l).out 3840 0
  flies P e 4 (.pick true false 2) [(2, 3834), (1, 3836)] 0 x 0 j && flies P e 4 (.pick true false 2) [(2, 3834), (1, 3836)] 0 x 1 j &&
  (P l).alu (some l) 3838 0 (one .sub) [x l, (P l).out 3837 0] && (P l).alu none 3839 0 (one .mul) [(P l).out 3838 0, .lit 0x3fb8aa3b] &&
  (P l).approx none 3840 0 .ex2 false [(P l).out 3839 0] &&
  flies P e 4 .add [(2, 3841), (1, 3843)] 0 y 0 j && flies P e 4 .add [(2, 3841), (1, 3843)] 0 y 1 j &&
  (P l).approx none 3845 0 .rcp true [(P l).out 3844 0] && (P l).alu none 3846 0 (one .fma) [y l, (P l).out 3845 0, .var 213]

/-- The affine value of an output, and for the first eight its sigmoid and what is made of it. -/
noncomputable def affines (P : Log) (l : Nat) : Bool :=
  P.sums 3770 20 && P.alu none 3810 0 (one .div) [P.out 3763 0, .lit 0x46a00000] && P.alu none 3814 0 (one .add) [P.out 3810 0, .var 210] &&
  P.approx none 3815 0 .rsqrt false [P.out 3814 0] && P.alu none 3816 0 (one .mul) [P.out 3809 0, P.out 3815 0] &&
  P.alu none 3819 0 (one .fma) [P.out 3816 0, P.out 3817 0, P.out 3818 0] &&
  (Nat.ble 8 l || P.alu none 3822 0 (one .mul) [P.out 3819 0, .lit 0xbfb8aa3b] && P.approx none 3823 0 .ex2 false [P.out 3822 0] &&
    P.alu none 3824 0 (one .add) [P.out 3823 0, .lit 0x3f800000] && P.approx none 3825 0 .rcp true [P.out 3824 0] &&
    bif Nat.blt l 4 then P.alu none 3827 0 (one .add) [P.out 3825 0, .var 211] else P.alu none 3829 0 (one .mul) [P.out 3825 0, .var 212])

/-- What a body leaves in register 3431. -/
def made (P : Log) (l : Nat) : Term := bif Nat.blt l 4 then P.out 3827 0 else bif Nat.blt l 8 then P.out 3829 0 else P.out 3819 0
def squared (P : Nat → Log) (l : Nat) : Term := bif Nat.blt l 20 then (P l).out 3752 0 else .lit 0
abbrev halves : List (Nat × Nat) := [(16, 3754), (8, 3756), (4, 3758), (2, 3760), (1, 3762)]

theorem body_ok : ∀ o : Bool, ∀ l < 24, affines (mixBody o l) l = true := by decide +kernel
theorem body_sq : ∀ o : Bool, ∀ l < 20, (mixBody o l).alu none 3752 0 (one .add) [(mixBody o l).out 3751 0, .lit 0] = true := by decide +kernel
theorem body_fly : ∀ o : Bool, ∀ i < 5, ∀ j < 32, flies (mixBody o) id 32 .add halves 0 (squared (mixBody o)) i j = true := by decide +kernel
theorem body_row : ∀ o : Bool, ∀ i < 4, ∀ j < 4, starts (mixBody o) (laneOf i) j = true := by decide +kernel
theorem body_col : ∀ o : Bool, ∀ j < 4, ∀ i < 4, scales (mixBody o) (laneOf · j) 1 2 3847 (fun l => (mixBody o l).out 3846 0) i = true := by decide +kernel
theorem body_bank : ∀ o : Bool, ∀ l < 24, (8 ≤ l → (mixBody o l).bank.get 3471 = some ((mixBody o l).out 3853 0)) ∧ (mixBody o l).bank.get 3431 = some (made (mixBody o l) l) := by decide +kernel
theorem pass_row : ∀ o : Bool, ∀ i < 4, ∀ j < 4, scales (mixPass o) (laneOf i) 2 1 3856 (fun _ => .var 100) j = true := by decide +kernel
theorem pass_col : ∀ o : Bool, ∀ j < 4, ∀ i < 4, scales (mixPass o) (laneOf · j) 1 2 3863 (fun l => (mixPass o l).out 3862 0) i = true := by decide +kernel
theorem pass_bank : ∀ o : Bool, (mixPass o 0).bank.get 3471 = some ((mixPass o 0).out 3869 0) ∧ (mixPass o 0).bank.get 3431 = some (.var 101) := by decide +kernel
theorem end_word : ∀ z : Bool, ∀ l < 24, ((mixEnd z l).arg 3881 0 1).known (some l) = .var (if l < 8 then 101 else 100) := by decide +kernel

/-! ## What they say -/

variable {P : Nat → Log} {ρ : Nat → Valuation}

theorem Runs.rescale (R : Runs P ρ) {e X Y : Nat → Nat} {m m' pc eps : Nat} {x : Nat → Term} (h : ∀ j < 4, scales P e m m' pc x j = true) (he : ∀ j < 4, ρ (e j) 213 = eps)
    (hx : ∀ j < 4, X j = (x (e j)).eval (ρ (e j)) ∧ X j < 2 ^ 32) (hy : ∀ j < 4, Y j = ρ (e j) ((P (e j)).at (pc + 6) 0 0)) :
    Scaling.Rescale eps [m, m'] X Y ∧ ∀ j < 4, Y j < 2 ^ 32 := by
  simp only [scales, Bool.and_eq_true] at h
  have l32 : ∀ j < 4, e j < 32 := fun j hj => by
    have := (h j hj).1.1.1.1; simp only [flies, Bool.and_eq_true, Nat.blt_eq] at this; exact this.1.1.1
  have B := R.fly (e := e) (w := 4) (op := .add) (ps := [(m, pc), (m', pc + 2)]) (n := 0) hx (fun i hi j hj => by
    obtain rfl | rfl : i = 0 ∨ i = 1 := by simp at hi; omega
    exacts [(h j hj).1.1.1.1, (h j hj).1.1.1.2]) (by simp)
  have g4 : ∀ j < 4, FP .mul [X j, ρ (e j) ((P (e j)).at (pc + 5) 0 0)] (Y j) := fun j hj => by
    rw [(hx j hj).1, hy j hj]; exact R.alu (l32 j hj) (.inl rfl) (h j hj).2
  refine ⟨⟨_, B, fun j hj => ⟨_, _, ?_, R.approx (l32 j hj) (.inl rfl) (h j hj).1.2, g4 j hj⟩⟩, fun j hj => AluOp.gives_f32_lt (g4 j hj)⟩
  rw [← he j hj]; exact R.alu (l32 j hj) (.inl rfl) (h j hj).1.1.2

theorem Runs.row (R : Runs P ρ) {e X Y : Nat → Nat} {eps : Nat} (h : ∀ j < 4, starts P e j = true) (he : ∀ j < 4, ρ (e j) 213 = eps)
    (hx : ∀ j < 4, X j = ρ (e j) ((P (e j)).at 3819 0 0) ∧ X j < 2 ^ 32) (hy : ∀ j < 4, Y j = ρ (e j) ((P (e j)).at 3846 0 0)) :
    Scaling.FirstRow eps X Y ∧ ∀ j < 4, Y j < 2 ^ 32 := by
  simp only [starts, Bool.and_eq_true] at h
  have l32 : ∀ j < 4, e j < 32 := fun j hj => by
    have := (h j hj).1.1.1.1.1.1.1.1; simp only [flies, Bool.and_eq_true, Nat.blt_eq] at this; exact this.1.1.1
  have B := R.fly (e := e) (w := 4) (op := .pick true false 2) (ps := [(2, 3834), (1, 3836)]) (n := 0) hx (fun i hi j hj => by
    obtain rfl | rfl : i = 0 ∨ i = 1 := by simp at hi; omega
    exacts [(h j hj).1.1.1.1.1.1.1.1, (h j hj).1.1.1.1.1.1.1.2]) (by simp)
  have ex := fun j hj => R.approx (l32 j hj) (.inl rfl) (h j hj).1.1.1.1.2
  have C := R.fly (e := e) (w := 4) (op := .add) (ps := [(2, 3841), (1, 3843)]) (n := 0) (x := fun l => (P l).out 3840 0) (X := fun j => ρ (e j) ((P (e j)).at 3840 0 0))
    (fun j hj => ⟨rfl, (ex j hj).1⟩) (fun i hi j hj => by
    obtain rfl | rfl : i = 0 ∨ i = 1 := by simp at hi; omega
    exacts [(h j hj).1.1.1.2, (h j hj).1.1.2]) (by simp)
  have g : ∀ j < 4, FP .fma [ρ (e j) ((P (e j)).at 3840 0 0), ρ (e j) ((P (e j)).at 3845 0 0), eps] (Y j) := fun j hj => by
    rw [← he j hj, hy j hj]; exact R.alu (l32 j hj) (.inl rfl) (h j hj).2
  refine ⟨⟨_, _, _, B, fun j hj => ⟨_, _, ?_, R.alu (l32 j hj) (.inl rfl) (h j hj).1.1.1.1.1.2, ex j hj⟩, C, fun j hj => ⟨_, R.approx (l32 j hj) (.inl rfl) (h j hj).1.2, g j hj⟩⟩, fun j hj => AluOp.gives_f32_lt (g j hj)⟩
  rw [(hx j hj).1]; exact R.alu (l32 j hj) (.inr rfl) (h j hj).1.1.1.1.1.1.2

section
variable {a : RowInput} {z : Bool} {sq : Nat → Nat} {parts : Nat → Nat → Nat} {ρ : Nat → Nat → Valuation}

theorem MixRun.body (h : MixRun a z sq parts ρ) : Runs (mixBody (a.iters == 1)) (ρ 0) := h.runs 0 (Nat.zero_le _)
theorem MixRun.pass (h : MixRun a z sq parts ρ) {k : Nat} (h0 : 0 < k) (hk : k < a.iters) : Runs (mixPass (k + 1 == a.iters)) (ρ k) := by
  have := h.runs k hk.le; unfold mixLeg at this; rwa [ite_eq_right h0.ne', ite_eq_right hk.ne] at this

/-- The affine values. -/
noncomputable def mixAffine (a : RowInput) (ρ : Nat → Nat → Valuation) (l : Nat) : Nat := ρ 0 l ((mixBody (a.iters == 1) l).at 3819 0 0)

theorem MixRun.affine (h : MixRun a z sq parts ρ) {b : RowOutput}
    (hs : ∀ s < 20, SplitSquares s 4 (fun h r c d => FP .fma [wide (b.residual r h), wide (b.residual r h), c] d) (sq s)) (hp : ∀ j < 24, ∀ s < 20, Product a b s j (parts j s)) :
    Affine a b (mixAffine a ρ) := by
  have R := h.body
  generalize ho : (a.iters == 1) = o at R
  have e0 : mixLeg a.iters z 0 = mixBody o := by rw [← ho]; rfl
  have hq := h.squares; have hpr := h.products; have hsc := h.scale; have hba := h.base
  rw [e0] at hq hpr hsc hba
  have sqs : ∀ s < 20, FP .add [sq s, 0] (ρ 0 s ((mixBody o s).at 3752 0 0)) := fun s hs => by
    rw [← hq s hs]; exact R.alu (by omega) (.inl rfl) (body_sq o s hs)
  have B := R.fly (e := id) (w := 32) (op := .add) (ps := halves) (n := 0) (x := squared (mixBody o)) (X := fun l => (squared (mixBody o) l).eval (ρ 0 l)) (fun j hj => ⟨rfl, by
    unfold squared
    by_cases hj : j < 20
    · rw [show Nat.blt j 20 = true by simpa using hj]; exact AluOp.gives_f32_lt (sqs j hj)
    · rw [show Nat.blt j 20 = false from Bool.eq_false_iff.2 (by simpa using hj)]; exact Nat.two_pow_pos _⟩) (body_fly o) (by simp)
  refine ⟨_, _, fun s _ => ?_, B, fun j hj => ⟨parts j, ?_⟩⟩
  · unfold squared
    split
    · next hs' => rw [show Nat.blt s 20 = true by simpa using hs']; exact ⟨_, hs s hs', sqs s hs'⟩
    · next hs' => rw [show Nat.blt s 20 = false from Bool.eq_false_iff.2 (by simpa using hs')]; rfl
  · have c := body_ok o j hj
    have l32 : j < 32 := by omega
    simp only [affines, Bool.and_eq_true] at c
    obtain ⟨⟨⟨⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, c5⟩, c6⟩, -⟩ := c
    have g3 := R.alu l32 (.inl rfl) c3
    have g6 := R.alu l32 (.inl rfl) c6
    simp only [List.map_cons, List.map_nil, show (Term.var 210).eval (ρ 0 j) = _ from (h.held 0 (Nat.zero_le _) j l32).1,
      show ((mixBody o j).out 3817 0).eval (ρ 0 j) = _ from hsc j hj, show ((mixBody o j).out 3818 0).eval (ρ 0 j) = _ from hba j hj] at g3 g6
    refine ⟨_, _, _, _, _, hp j hj, R.sum l32 (by decide) (hpr j hj) c1, R.alu l32 (.inl rfl) c2, g3, R.approx l32 (.inl rfl) c4, R.alu l32 (.inl rfl) c5, ?_⟩
    unfold mixAffine; rw [ho]; exact g6

/-- What the body has made stays; `100` is the weight. -/
theorem MixRun.keeps (h : MixRun a z sq parts ρ) {l : Nat} (hl : l < 24) : ∀ k < a.iters, ρ (k + 1) l 101 = (made (mixBody (a.iters == 1) l) l).eval (ρ 0 l) := by
  intro k
  induction k with
  | zero => intro hk; exact h.next 0 hk l (by omega) 1 (by decide) _ (body_bank _ l hl).2
  | succ k ih =>
    intro hk
    refine (h.next (k + 1) hk l (by omega) 1 (by decide) (.var 101) ?_).trans (ih (by omega))
    unfold mixLeg; rw [ite_eq_right (by omega), ite_eq_right (by omega)]; exact (pass_bank _).2

theorem MixRun.word (h : MixRun a z sq parts ρ) {l : Nat} (hl : l < 24) : mixWord a.iters z ρ l = if l < 8 then (made (mixBody (a.iters == 1) l) l).eval (ρ 0 l) else ρ a.iters l 100 := by
  have i1 := h.iters
  have R := h.runs a.iters le_rfl
  unfold mixWord
  rw [← known_eval (c := some l) (by intro x hx; cases hx; exact R.lane l (by omega)), end_word z l hl]
  split
  · have := h.keeps hl (a.iters - 1) (by omega); rwa [Nat.sub_add_cancel i1] at this
  · rfl

theorem MixRun.sigmoid (h : MixRun a z sq parts ρ) {l : Nat} (hl : l < 8) :
    ∃ u, Sigmoid (mixAffine a ρ l) u ∧ if l < 4 then FP .add [u, a.preEps] (mixWord a.iters z ρ l) else FP .mul [u, a.postScale] (mixWord a.iters z ρ l) := by
  have R := h.body
  rw [h.word (by omega), ite_eq_left hl]
  unfold mixAffine
  generalize (a.iters == 1) = o at R ⊢
  have c := body_ok o l (by omega)
  have l32 : l < 32 := by omega
  have H := h.held 0 (Nat.zero_le _) l l32
  simp only [affines, Bool.and_eq_true, Bool.or_eq_true, show Nat.ble 8 l = false from Bool.eq_false_iff.2 (by simpa using hl), Bool.false_eq_true, false_or] at c
  obtain ⟨-, ⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, c5⟩ := c
  refine ⟨_, ⟨_, _, _, R.alu l32 (.inl rfl) c1, R.approx l32 (.inl rfl) c2, R.alu l32 (.inl rfl) c3, R.approx l32 (.inl rfl) c4⟩, ?_⟩
  unfold made
  split
  · next h4 =>
    rw [show Nat.blt l 4 = true by simpa using h4] at c5 ⊢
    have := R.alu l32 (.inl rfl) c5
    rw [← H.2.1]; exact this
  · next h4 =>
    rw [show Nat.blt l 4 = false from Bool.eq_false_iff.2 (by simpa using h4)] at c5 ⊢
    rw [show Nat.blt l 8 = true by simpa using hl]
    have := R.alu l32 (.inl rfl) c5
    rw [← H.2.2.1]; exact this

theorem MixRun.sinkhorn (h : MixRun a z sq parts ρ) {logits out : Nat → Nat → Nat} (hl : ∀ i < 4, ∀ j < 4, logits i j = mixAffine a ρ (laneOf i j)) (ho : ∀ i < 4, ∀ j < 4, out i j = mixWord a.iters z ρ (laneOf i j)) :
    Scaling.Sinkhorn a.iters a.sinkhornEps logits out := by
  have i1 := h.iters
  have c24 : ∀ {i j}, i < 4 → j < 4 → 8 ≤ laneOf i j ∧ laneOf i j < 24 := by unfold laneOf; omega
  have eps : ∀ k ≤ a.iters, ∀ i < 4, ∀ j < 4, ρ k (laneOf i j) 213 = a.sinkhornEps := fun k hk i hi j hj => (h.held k hk _ (by have := c24 hi hj; omega)).2.2.2
  -- the weights after `k` further passes
  let w : Nat → Nat → Nat → Nat := fun k => if k = a.iters - 1 then out else fun i j => ρ (k + 1) (laneOf i j) 100
  have wv : ∀ k, ∀ i < 4, ∀ j < 4, w k i j = ρ (k + 1) (laneOf i j) 100 := fun k i hi j hj => by
    unfold w; split
    · next e => rw [ho i hi j hj, h.word (c24 hi hj).2, ite_eq_right (by have := c24 hi hj; omega), e, Nat.sub_add_cancel i1]
    · rfl
  have R := h.body
  have w0 : ∀ i < 4, ∀ j < 4, w 0 i j = ρ 0 (laneOf i j) ((mixBody (a.iters == 1) (laneOf i j)).at 3853 0 0) := fun i hi j hj => by
    rw [wv 0 i hi j hj]; exact h.next 0 i1 (laneOf i j) (by have := c24 hi hj; omega) 0 (by decide) _ ((body_bank _ _ (c24 hi hj).2).1 (c24 hi hj).1)
  have wS : ∀ k, 0 < k → k < a.iters → ∀ i < 4, ∀ j < 4, w k i j = ρ k (laneOf i j) ((mixPass (k + 1 == a.iters) (laneOf i j)).at 3869 0 0) := fun k k0 hk i hi j hj => by
    rw [wv k i hi j hj]
    refine h.next k hk (laneOf i j) (by have := c24 hi hj; omega) 0 (by decide) ((mixPass (k + 1 == a.iters) (laneOf i j)).out 3869 0) ?_
    unfold mixLeg; rw [ite_eq_right k0.ne', ite_eq_right hk.ne]; exact (pass_bank _).1
  unfold mixAffine at hl
  generalize (a.iters == 1) = o at R hl w0
  have logit : ∀ i < 4, ∀ j < 4, logits i j < 2 ^ 32 := fun i hi j hj => by
    have c := body_ok o _ (c24 hi hj).2
    simp only [affines, Bool.and_eq_true] at c
    rw [hl i hi j hj]; exact AluOp.gives_f32_lt (R.alu (by have := c24 hi hj; omega) (.inl rfl) c.1.2)
  have F := fun i (hi : i < 4) => R.row (e := laneOf i) (X := logits i) (Y := fun j => ρ 0 (laneOf i j) ((mixBody o (laneOf i j)).at 3846 0 0)) (body_row o i hi) (eps 0 (Nat.zero_le _) i hi)
    (fun j hj => ⟨hl i hi j hj, logit i hi j hj⟩) (fun _ _ => rfl)
  have C := fun j (hj : j < 4) => R.rescale (e := (laneOf · j)) (X := fun i => ρ 0 (laneOf i j) ((mixBody o (laneOf i j)).at 3846 0 0)) (Y := fun i => w 0 i j) (body_col o j hj) (fun i hi => eps 0 (Nat.zero_le _) i hi j hj)
    (fun i hi => ⟨rfl, (F i hi).2 j hj⟩) (fun i hi => w0 i hi j hj)
  have step : ∀ k, k + 1 < a.iters → (∀ i < 4, ∀ j < 4, w k i j < 2 ^ 32) → (∃ row : Nat → Nat → Nat, (∀ i < 4, Scaling.Rescale a.sinkhornEps [2, 1] (w k i) (row i)) ∧
      ∀ j < 4, Scaling.Rescale a.sinkhornEps [1, 2] (fun i => row i j) (fun i => w (k + 1) i j)) ∧ ∀ i < 4, ∀ j < 4, w (k + 1) i j < 2 ^ 32 := fun k hk lt => by
    have R := h.pass (Nat.succ_pos k) hk
    have wS := wS (k + 1) (Nat.succ_pos k) hk
    generalize (k + 1 + 1 == a.iters) = o at R wS
    have F := fun i (hi : i < 4) => R.rescale (e := laneOf i) (X := w k i) (Y := fun j => ρ (k + 1) (laneOf i j) ((mixPass o (laneOf i j)).at 3862 0 0)) (pass_row o i hi) (eps (k + 1) hk.le i hi)
      (fun j hj => ⟨wv k i hi j hj, lt i hi j hj⟩) (fun _ _ => rfl)
    have C := fun j (hj : j < 4) => R.rescale (e := (laneOf · j)) (X := fun i => ρ (k + 1) (laneOf i j) ((mixPass o (laneOf i j)).at 3862 0 0)) (Y := fun i => w (k + 1) i j) (pass_col o j hj) (fun i hi => eps (k + 1) hk.le i hi j hj)
      (fun i hi => ⟨rfl, (F i hi).2 j hj⟩) (fun i hi => wS i hi j hj)
    exact ⟨⟨_, fun i hi => (F i hi).1, fun j hj => (C j hj).1⟩, fun i hi j hj => (C j hj).2 i hi⟩
  have lt : ∀ k < a.iters, ∀ i < 4, ∀ j < 4, w k i j < 2 ^ 32 := fun k => by
    induction k with
    | zero => exact fun _ i hi j hj => (C j hj).2 i hi
    | succ k ih => exact fun hk => (step k hk (ih (by omega))).2
  refine ⟨_, w 0, fun i hi => (F i hi).1, fun j hj => (C j hj).1, w, rfl, ?_, fun k hk => (step k (by omega) (lt k (by omega))).1⟩
  unfold w; rw [ite_eq_left rfl]

/-- **What Mix stores for a token.** -/
theorem MixRun.numbers (h : MixRun a z sq parts ρ) {b : RowOutput}
    (hs : ∀ s < 20, SplitSquares s 4 (fun h r c d => FP .fma [wide (b.residual r h), wide (b.residual r h), c] d) (sq s)) (hp : ∀ j < 24, ∀ s < 20, Product a b s j (parts j s))
    (pre : ∀ r < 4, b.pre r = mixWord a.iters z ρ r) (post : ∀ r < 4, b.post r = mixWord a.iters z ρ (4 + r)) (comb : ∀ i < 4, ∀ j < 4, b.comb i j = mixWord a.iters z ρ (8 + 4 * i + j)) :
    ∃ v, Affine a b v ∧
      (∀ r < 4, ∃ u w, Sigmoid (v r) u ∧ FP .add [u, a.preEps] (b.pre r) ∧ Sigmoid (v (4 + r)) w ∧ FP .mul [w, a.postScale] (b.post r)) ∧
      ∀ logits : Nat → Nat → Nat, (∀ i < 4, ∀ j < 4, logits i j = v (8 + 4 * i + j)) → Scaling.Sinkhorn a.iters a.sinkhornEps logits b.comb := by
  refine ⟨_, h.affine hs hp, fun r hr => ?_, fun logits hl => h.sinkhorn hl comb⟩
  obtain ⟨u, h1, h2⟩ := h.sigmoid (l := r) (by omega)
  obtain ⟨w, h3, h4⟩ := h.sigmoid (l := 4 + r) (by omega)
  rw [ite_eq_left hr, ← pre r hr] at h2
  rw [ite_eq_right (by omega), ← post r hr] at h4
  exact ⟨u, w, h1, h2, h3, h4⟩

end

#print axioms MixRun.numbers
end Lachesis.MegaMhc
