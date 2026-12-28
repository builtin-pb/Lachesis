import Kernels.MegaMhc.Reckon
import Kernels.MegaMhc.LegsN0
import Kernels.MegaMhc.LegsN1
import Kernels.MegaMhc.LegsN2

/-! # What Norm reckons for a ticket

`NormRun.numbers`: the 32 lanes' numbers over a ticket, a partition of a pair of rows, are related as `Normalize` says of that partition, for each row that there is. -/

namespace Lachesis.MegaMhc
open Front Flow
open Lachesis.Float (Arith)

/-- The legs of a ticket of partition `p`, by lanes; `s`: the pair has its second row. -/
noncomputable def normLeg (p : Nat) (s : Bool) (l : Nat) : Log :=
  match p, l with
  | 0, 0 => bif s then legNB00two else legNB00one
  | 0, 1 => bif s then legNB01two else legNB01one
  | 0, _ => bif s then legNB0two else legNB01one
  | 1, 0 => bif s then legNB10two else legNB10one
  | 1, 1 => bif s then legNB11two else legNB11one
  | 1, _ => bif s then legNB1two else legNB11one
  | _, 0 => bif s then legNB20two else legNB20one
  | _, 1 => bif s then legNB21two else legNB21one
  | _, _ => bif s then legNB2two else legNB21one

/-- The packs of partition `p` are from this on. -/
abbrev packs (p : Nat) : Nat := p * 20 / 3

/-- Where a partition's `m`-th pack is loaded, by which of the rounds: the words of row `r`, or for `r = 2` the weights. -/
def loadAt (r m : Nat) : Nat × Nat := match m with
  | 0 => ([3951, 3955, 3958].getD r 0, 0)
  | 1 => ([3965, 3968, 3972].getD r 0, 0)
  | m + 2 => ([4054, 4059, 4063].getD r 0, m)

/-- Number `i` of the `m`-th pack, of those words. -/
noncomputable def normHalf (p : Nat) (s : Bool) (ρ : Nat → Valuation) (r m i : Nat) : Nat :=
  bits (ρ (i / 8) ((normLeg p s (i / 8)).at (loadAt r m).1 (loadAt r m).2 (i % 8 / 2))) (16 * (i % 2)) 16

/-- The lanes' numbers over a ticket, with the words loaded: of the pair's row `r`, `sq r` are the partial sums of the squares and `x1 r` the activation. -/
structure NormRun (a : RowInput) (p : Nat) (s : Bool) (sq x1 : Nat → Nat → Nat) (ρ : Nat → Valuation) : Prop where
  part : p < 3
  runs : Runs (normLeg p s) ρ
  held : ∀ l < 32, ρ l 268 = a.normEps ∧ ρ l 269 = a.normScale
  squares : ∀ r < 2, (r = 1 → s = true) → ∀ i < 20, ρ r ((normLeg p s r).at (3993 + 2 * i) 0 0) = sq r i
  rows : ∀ r < 2, (r = 1 → s = true) → ∀ m < packs (p + 1) - packs p, ∀ i < 256, normHalf p s ρ r m i = x1 r (256 * (packs p + m) + i)
  weight : ∀ m < packs (p + 1) - packs p, ∀ i < 256, normHalf p s ρ 2 m i = a.weight (256 * (packs p + m) + i)

/-- Number `i` of the `m`-th pack of row `r`, as the lanes store it. -/
noncomputable def normWord (p : Nat) (s : Bool) (ρ : Nat → Valuation) (r m i : Nat) : Nat :=
  bits (((normLeg p s (i / 8)).arg (4141 + 2 * r) m (1 + i % 8 / 2)).eval (ρ (i / 8))) (16 * (i % 2)) 16

/-! ## The checks -/

set_option maxRecDepth 100000

/-- A row's scale, which its lane reckons and all hear. -/
noncomputable def scaled (p : Nat) (s : Bool) (r : Nat) : Bool :=
  let P := normLeg p s r
  P.sums 3993 20 && P.alu none 4033 0 (one .mul) [P.out 4032 0, .lit 0x394ccccd] && P.alu none 4034 0 (one .add) [P.out 4033 0, .var 268] &&
  P.approx none 4035 0 .rsqrt false [P.out 4034 0] && P.alu none 4036 0 (one .mul) [P.out 4035 0, .var 269] &&
  (List.range 32).all fun l => (normLeg p s l).hears P l r (4037 + r) 0 (P.out 4036 0)

/-- Two numbers of row `r`: the `k`-th word of the `m`-th pack times the scale, times the weights, rounded and stored. -/
noncomputable def weighed (P : Log) (r m k : Nat) : Bool :=
  let x := Term.var (P.at (loadAt r m).1 (loadAt r m).2 k)
  let w := Term.var (P.at (loadAt 2 m).1 (loadAt 2 m).2 k)
  let c := P.out (4037 + r) 0
  let q := 17 * k + 8 * r
  let q' := 17 * k + 7 * r
  P.alu none (4076 + q) m (both .mul) [packed (low x) (high x), packed c c] && P.alu none (4078 + q') m (both .mul) [P.out (4076 + q) m, packed (low w) (high w)] &&
  P.alu none (4080 + q') m narrow [.part (P.out (4078 + q') m) 32 32, .part (P.out (4078 + q') m) 0 32] && decide (P.arg (4141 + 2 * r) m (1 + k) = P.out (4080 + q') m)

theorem scaled_ok : ∀ p < 3, ∀ s : Bool, ∀ r < 2, (r = 1 → s = true) → scaled p s r = true := by decide +kernel
set_option synthInstance.maxHeartbeats 200000 in
set_option synthInstance.maxSize 1000 in
theorem weighed_ok : ∀ p < 3, ∀ s : Bool, ∀ l < 3, ∀ r < 2, (r = 1 → s = true) → ∀ m < packs (p + 1) - packs p, ∀ k < 4, weighed (normLeg p s l) r m k = true := by decide +kernel

theorem normLeg_class (p : Nat) (s : Bool) (l : Nat) : normLeg p s l = normLeg p s (min l 2) := by
  rcases l with _ | _ | l
  · rfl
  · rfl
  · rw [show min (l + 1 + 1) 2 = 2 by omega]; rcases p with _ | _ | p <;> rfl

/-! ## What they say -/

variable {a : RowInput} {p : Nat} {s : Bool} {sq x1 : Nat → Nat → Nat} {ρ : Nat → Valuation}

/-- **What Norm stores for a row of its ticket.** -/
theorem NormRun.numbers (h : NormRun a p s sq x1 ρ) {r : Nat} (hr : r < 2) (hs : r = 1 → s = true) {y : Nat → Nat}
    (hy : ∀ m < packs (p + 1) - packs p, ∀ i < 256, y (256 * (packs p + m) + i) = normWord p s ρ r m i) :
    ∃ total mean t inv scale, SumFromZero 20 (sq r) total ∧
      FP .mul [total, 0x394ccccd] mean ∧ FP .add [mean, a.normEps] t ∧
      Float.Holds .rsqrt false [t] inv ∧ FP .mul [inv, a.normScale] scale ∧
      ∀ q, p * 20 / 3 ≤ q → q < (p + 1) * 20 / 3 → ∀ i < 256,
        let h := 256 * q + i
        ∃ u v, FP .mul [wide (x1 r h), scale] u ∧ FP .mul [u, wide (a.weight h)] v ∧ Narrow v (y h) := by
  have R := h.runs
  have r32 : r < 32 := by omega
  have c := scaled_ok p h.part s r hr hs
  simp only [scaled, Bool.and_eq_true] at c
  obtain ⟨⟨⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, c5⟩, c6⟩ := c
  have g3 := R.alu r32 (.inl rfl) c3
  have g5 := R.alu r32 (.inl rfl) c5
  simp only [List.map_cons, List.map_nil, show (Term.var 268).eval (ρ r) = _ from (h.held r r32).1] at g3
  simp only [List.map_cons, List.map_nil, show (Term.var 269).eval (ρ r) = _ from (h.held r r32).2] at g5
  refine ⟨_, _, _, _, _, R.sum r32 (by decide) (h.squares r hr hs) c1, R.alu r32 (.inl rfl) c2, g3, R.approx r32 (.inl rfl) c4, g5, fun q h1 h2 i hi => ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h1
  have hm : m < packs (p + 1) - packs p := by unfold packs; omega
  have l32 : i / 8 < 32 := by omega
  have hu : i % 2 < 2 := by omega
  have hc : ρ (i / 8) ((normLeg p s (i / 8)).at (4037 + r) 0 0) = ρ r ((normLeg p s r).at 4036 0 0) :=
    (R.hears l32 (List.all_eq_true.1 c6 _ (List.mem_range.2 l32))).trans (Nat.mod_eq_of_lt (AluOp.gives_f32_lt g5))
  have w := weighed_ok p h.part s (min (i / 8) 2) (by omega) r hr hs m hm (i % 8 / 2) (by omega)
  rw [← normLeg_class] at w
  simp only [weighed, Bool.and_eq_true, decide_eq_true_eq] at w
  obtain ⟨⟨⟨w1, w2⟩, w3⟩, w4⟩ := w
  have f1 := both_lane (R.alu l32 (.inl rfl) w1) hu
  have f2 := both_lane (R.alu l32 (.inl rfl) w2) hu
  have f3 := narrow_lane (R.alu l32 (.inl rfl) w3) hu
  have ex := h.rows r hr hs m hm i hi
  have ew := h.weight m hm i hi
  unfold normHalf at ex ew
  simp only [List.map_cons, List.map_nil] at f1 f2
  rw [packed_halves _ _ hu, packed_same (t := (normLeg p s (i / 8)).out (4037 + r) 0) _ (hc.trans_lt (AluOp.gives_f32_lt g5)) hu] at f1
  rw [packed_halves _ _ hu] at f2
  simp only [Log.out, Term.eval] at f1 f2 f3
  rw [ex, hc] at f1
  rw [ew] at f2
  refine ⟨_, _, f1, f2, ?_⟩
  show Narrow _ (y (256 * (packs p + m) + i))
  rw [hy m hm i hi]
  unfold normWord
  rw [w4]
  simp only [Log.out, Term.eval]
  rcases (by omega : i % 2 = 0 ∨ i % 2 = 1) with e | e <;> rw [e] at f3 ⊢ <;> exact f3

#print axioms NormRun.numbers
end Lachesis.MegaMhc
