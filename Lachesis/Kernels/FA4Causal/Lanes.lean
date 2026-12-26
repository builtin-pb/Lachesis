import Kernels.FA4Causal.Read
import Kernels.FA4Causal.Reckon
import Proofs.Kit.Value.Packed

/-! # The text's operations on pairs of numbers, one number at a time, in the terms of `Reckon` -/

namespace Lachesis.FA4Causal.V
open Front Flow
open Lachesis.Float (bf16 f32 Arith)

section
variable {o : Arith} {xs : List Nat} {w n : Nat} {f : Nat → Nat}

theorem G_lt (h : G o xs w) : w < 2 ^ 32 := AluOp.gives_f32_lt h
theorem G_mod (h : G o xs w) : G o (xs.map (· % 2 ^ 32)) w := by
  have e : (AluOp.flt o f32 1 .rn false false).lanes (xs.map (· % 2 ^ 32)) = (AluOp.flt o f32 1 .rn false false).lanes xs := by
    simp only [AluOp.lanes, List.range_one, List.map_cons, List.map_nil, List.map_map]
    rw [show ((fun x => f32.ex false (x / 2 ^ (0 * f32.bits))) ∘ fun x => x % 2 ^ 32) = fun x => f32.ex false (x / 2 ^ (0 * f32.bits)) from funext fun x => ?_]
    simp only [Function.comp, Nat.zero_mul, pow_zero, Nat.div_one]; exact Float.f32_ex_mod ..
  unfold G at h ⊢
  simpa only [AluOp.gives, AluOp.unspec, AluOp.apply, e] using h

theorem pack_parts {lo hi : Nat} (h : (AluOp.pack 32).gives [lo, hi] w = true) : bits w 0 32 = lo % 2 ^ 32 ∧ bits w 32 32 = hi % 2 ^ 32 := by
  have e : w = cat 32 hi lo := by simpa [AluOp.gives, AluOp.unspec, AluOp.apply, AluOp.lanes] using h
  subst e; unfold cat bits; constructor <;> omega
/-- One of two numbers side by side. -/
theorem two (h : (AluOp.flt o f32 2 .rn false false).gives xs w = true) {i : Nat} (hi : i < 2) : G o (xs.map fun v => bits v (32 * i) 32) (bits w (32 * i) 32) := Float.packed_lane h hi

theorem bf_bits {e : Float.Ex} {w : Nat} (h : bf16.round .rn false false e = some w) : w < 2 ^ 16 := by
  have hi : ∀ s, bf16.inf s = some (bf16.sign s + 0x7f80) := by intro s; cases s <;> rfl
  have hs : ∀ s, bf16.sign s ≤ 2 ^ 15 := by intro s; cases s <;> decide
  have hl : bf16.low = 0 := rfl
  cases e with
  | nan c => cases c <;> simp [Float.Fmt.round, hl] at h; rw [← h]; decide
  | inf s => simp [Float.Fmt.round, hi, hl] at h; have := hs s; omega
  | num s n d q =>
    have := hs s
    simp only [Float.Fmt.round, hi, show bf16.maxFin = 32639 from rfl, hl, pow_zero, mul_one, Option.map_id'] at h
    split_ifs at h <;> simp only [Option.some.injEq] at h <;> omega

/-- What `Half` says. -/
def IsHalf (x w : Nat) : Prop := match bf16.round .rn false false (f32.ex false x) with | some v => w = v | none => w < 2 ^ 16 ∧ (bf16.model w).isNaN = true
theorem half_iff {x : Nat} : Half x w ↔ IsHalf x w := by
  have hl : (AluOp.fcvt (.flt f32) bf16 1 1 .rn false false false).lanes [x] = some (bf16, [bf16.round .rn false false (f32.ex false x)]) := by
    simp [AluOp.lanes, CvtSrc.bits, CvtSrc.ex, cvtFtz, -Nat.reducePow]
  unfold Half IsHalf
  cases e : bf16.round .rn false false (f32.ex false x) with
  | some v => rw [e] at hl; simp only [AluOp.gives, AluOp.unspec, AluOp.apply, hl]; simp
  | none =>
    rw [e] at hl; simp only [AluOp.gives, AluOp.unspec, hl, bits, show bf16.bits = 16 from rfl]; simp
    intro h; rw [Nat.mod_eq_of_lt h]
/-- Two numbers to bf16, the second the lower. -/
theorem halves {lo hi : Nat} (h : (AluOp.fcvt (.flt f32) bf16 2 1 .rn false false false).gives [hi, lo] w = true) : Half lo (bits w 0 16) ∧ Half hi (bits w 16 16) ∧ w < 2 ^ 32 := by
  rw [half_iff, half_iff]; unfold IsHalf
  have he : (AluOp.fcvt (.flt f32) bf16 2 1 .rn false false false).lanes [hi, lo] = some (bf16, [bf16.round .rn false false (f32.ex false lo), bf16.round .rn false false (f32.ex false hi)]) := by
    simp [AluOp.lanes, CvtSrc.bits, CvtSrc.ex, cvtFtz, -Nat.reducePow]
  have b1 : ∀ v, bits v 0 16 < 2 ^ 16 := fun v => Nat.mod_lt _ (by decide)
  have b2 : ∀ v, bits v 16 16 < 2 ^ 16 := fun v => Nat.mod_lt _ (by decide)
  cases e1 : bf16.round .rn false false (f32.ex false lo) <;> cases e2 : bf16.round .rn false false (f32.ex false hi) <;> rw [e1, e2] at he <;>
    simp only [AluOp.gives, AluOp.unspec, AluOp.apply, he, show bf16.bits = 16 from rfl] at h
  · simp at h; exact ⟨⟨b1 _, by simpa using h.2.1⟩, ⟨b2 _, by simpa using h.2.2⟩, h.1⟩
  · simp at h; exact ⟨⟨b1 _, by simpa using h.2.1⟩, by simpa using h.2.2, h.1⟩
  · simp at h; exact ⟨by simpa using h.2.1, ⟨b2 _, by simpa using h.2.2⟩, h.1⟩
  · have h1 := bf_bits e1; have h2 := bf_bits e2
    rename_i u v
    have : w = u + 2 ^ 16 * v := by simpa using h
    subst this; unfold bits; refine ⟨?_, ?_, ?_⟩ <;> omega

/-! ## The greatest of many -/

open private picked from Proofs.Kit.Value.Select in
theorem fold_pick : ∀ {xs : List Nat} {x : Nat}, Float.MaxInput x → (∀ y ∈ xs, Float.MaxInput y) →
    ∃ z ∈ x :: xs, (xs.map (f32.ex false)).foldl (Float.Ex.pick true false) (f32.ex false x) = f32.ex false z ∧ ∀ y ∈ x :: xs, (f32.ex false y).Below (f32.ex false z)
  | [], x, _, _ => ⟨x, .head _, rfl, fun y hy => by cases List.mem_singleton.1 hy; exact .refl _⟩
  | y :: xs, x, hx, h => by
    have hy := h y (.head _)
    obtain ⟨u, hu, hu1, e, hb⟩ : ∃ u, (u = x ∨ u = y) ∧ Float.MaxInput u ∧ Float.Ex.pick true false (f32.ex false x) (f32.ex false y) = f32.ex false u ∧ (f32.ex false x).Below (f32.ex false u) ∧ (f32.ex false y).Below (f32.ex false u) := by
      rcases picked hx hy with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨x, .inl rfl, hx, h1, .refl _, h2⟩
      · exact ⟨y, .inr rfl, hy, h1, h2, .refl _⟩
    obtain ⟨z, hz, h1, h2⟩ := fold_pick (xs := xs) hu1 fun w hw => h w (.tail _ hw)
    refine ⟨z, ?_, by rw [List.map_cons, List.foldl_cons, e, h1], fun w hw => ?_⟩
    · rcases List.mem_cons.1 hz with rfl | hz
      · rcases hu with rfl | rfl; exacts [.head _, .tail _ (.head _)]
      · exact .tail _ (.tail _ hz)
    · rcases List.mem_cons.1 hw with rfl | hw
      · exact hb.1.trans (h2 _ (.head _))
      rcases List.mem_cons.1 hw with rfl | hw
      · exact hb.2.trans (h2 _ (.head _))
      · exact h2 _ (.tail _ hw)
theorem pick_greatest {j : Nat} (h : G (.pick true false j) xs w) (h0 : xs ≠ []) : Greatest {x | x ∈ xs} w := fun hm => by
  obtain ⟨x, xs, rfl⟩ := List.exists_cons_of_ne_nil h0
  obtain ⟨z, hz, e, hb⟩ := fold_pick (hm x (.head _)) fun y hy => hm y (.tail _ hy)
  have : w = z := Float.scalar (o := .pick true false j) (m := .rn) (ftz := false) (f := f32) (by
    change f32.round .rn false false (((xs.map (f32.ex false)).foldl (Float.Ex.pick true false) (f32.ex false x))) = some z
    rw [e]; exact (hm z hz).round) h
  subst this; exact ⟨hz, hb⟩
end
end Lachesis.FA4Causal.V
