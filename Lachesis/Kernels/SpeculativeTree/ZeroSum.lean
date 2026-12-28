import Kernels.SpeculativeTree.FPRounds

/-! Only the sign of the final threshold matters to empty prefixes.
Track nonnegative words through every add, allowing even +∞. -/

namespace Lachesis.SpeculativeTree.Zero
open Lachesis.Float

set_option maxRecDepth 4096

private def NonnegWord (w : Nat) : Prop :=
  f32.ex false w = .inf false ∨ ∃ k e, f32.ex false w = .num false k 1 e

private theorem zero_word : NonnegWord 0 := .inr ⟨0, -149, rfl⟩

private theorem nonneg_of_le {w : Nat} (h : w ≤ 0x7F800000) : NonnegWord w := by
  rcases h.eq_or_lt with h | h
  · subst w
    exact .inl rfl
  · exact .inr (unsigned_ex h)

private theorem nonneg_round (k : Nat) (e : ℤ) :
    ∃ w, f32.round .rn false false (.num false k 1 e) = some w ∧ NonnegWord w := by
  simp only [Fmt.round, show f32.low = 0 from rfl, pow_zero, mul_one, Option.map_id',
    Fmt.sign, Bool.false_eq_true, ↓reduceIte, zero_add, show f32.maxFin = 0x7F7FFFFF from rfl,
    show f32.inf false = some 0x7F800000 from rfl]
  generalize (if k = 0 then 0 else f32.mag .rn false false k 1 e) = w
  split
  · exact ⟨_, rfl, nonneg_of_le (by omega)⟩
  · exact ⟨_, rfl, nonneg_of_le le_rfl⟩

private theorem nonneg_add {a b : Nat} (ha : NonnegWord a) (hb : NonnegWord b) :
    NonnegWord (fp .add a b) := by
  suffices ∃ w, f32.round .rn false false (Ex.add .rn (f32.ex false a) (f32.ex false b)) = some w ∧
      NonnegWord w by
    obtain ⟨w, hw, h⟩ := this
    rwa [fp_round (op := .add) (a := a) (b := b) hw]
  rcases ha with ha | ⟨n,e,ha⟩ <;> rcases hb with hb | ⟨m,f,hb⟩ <;> rw [ha,hb]
  · exact ⟨0x7F800000, rfl, .inl rfl⟩
  · exact ⟨0x7F800000, rfl, .inl rfl⟩
  · exact ⟨0x7F800000, rfl, .inl rfl⟩
  · have h : ¬ ((n : ℤ) * 2 ^ (e - min e f).toNat +
          (m : ℤ) * 2 ^ (f - min e f).toNat < 0) := not_lt.mpr (by positivity)
    simp [Ex.add, Ex.over, h]
    exact nonneg_round _ _

private theorem nonneg_sum {f : Nat → Nat} {xs : List Nat} (hf : ∀ z, NonnegWord (f z))
    {a : Nat} (ha : NonnegWord a) : NonnegWord (xs.foldl (fun x z => fp .add x (f z)) a) := by
  induction xs generalizing a with
  | nil => exact ha
  | cons i xs ih => exact ih (nonneg_add ha (hf i))

private theorem nonneg_tree {f : Nat → Nat} {h a : Nat} (hf : ∀ z, NonnegWord (f z)) :
    NonnegWord (balanced f h a) := by
  induction h generalizing a with
  | zero => exact hf _
  | succ h ih => exact nonneg_add (ih (a := a)) (ih (a := a + 2^h))

/-- Residual inputs are finite and nonnegative. The maximum picks +0. -/
theorem total_nonneg_word {r : Nat → Nat} (hr : ∀ z, r z = 0 ∨
    (f32.ex false (r z)).fin ∧ 0 < value (r z)) (m : Nat) :
    let s := ((List.range m).scanl (fun a c => fp .add a (chunkSum r c)) 0)[m]?.getD 0
    f32.ex false s = .inf false ∨ ∃ k e, f32.ex false s = .num false k 1 e := by
  dsimp only
  have hf : ∀ z, NonnegWord (r z) := by
    intro z
    rcases hr z with hz | ⟨hf,hp⟩
    · rw [hz]; exact zero_word
    obtain ⟨s,n,e,he⟩ := ex_num hf
    cases s
    · exact .inr ⟨_,_,he⟩
    simp [value, he, Ex.toRat] at hp
    have h : 0 ≤ (n : ℝ) * (2 : ℝ)^e := by positivity
    linarith
  rw [List.getElem?_scanl, ite_eq_left (by simp)]
  have hc : ∀ c, NonnegWord (chunkSum r c) :=
    fun c => nonneg_sum (fun w => nonneg_tree hf) zero_word
  exact nonneg_sum (xs := (List.range m).take m) hc zero_word

theorem total_nonneg {r : Nat → Nat} (hr : ∀ z, r z = 0 ∨
    (f32.ex false (r z)).fin ∧ 0 < value (r z)) (m : Nat) :
    0 ≤ value (((List.range m).scanl (fun a c => fp .add a (chunkSum r c)) 0)[m]?.getD 0) := by
  rcases total_nonneg_word hr m with hs | ⟨n,e,hs⟩
  · rw [value, hs]
    simp [Ex.toRat]
  · rw [value, hs]
    simp [Ex.toRat]
    positivity

theorem residual_nonneg {w : Walk} {t : Tree} {v : Nat}
    (hp : ∀ z < v, (f32.ex false (t.prob w.stop z)).fin ∧ 0 ≤ value (t.prob w.stop z))
    (z : Nat) :
    residual t w v z = 0 ∨ (f32.ex false (residual t w v z)).fin ∧
      0 < value (residual t w v z) := by
  by_cases hz : z < v
  · have h := hp z hz
    rw [residual, ite_eq_left hz]
    dsimp only
    split
    · exact .inl (pick_sub_self h)
    · obtain ⟨hf, he, hz⟩ := pick_sub_zero h
      rcases h.2.eq_or_lt with hq | hq
      · exact .inl (hz.mpr hq.symm)
      · exact .inr ⟨hf, he.symm ▸ hq⟩
  · exact .inl (by simp [residual, hz])

end Lachesis.SpeculativeTree.Zero
