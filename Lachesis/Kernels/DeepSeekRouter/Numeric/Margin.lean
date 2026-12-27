import Kernels.DeepSeekRouter.Numeric.Score
import Kernels.DeepSeekRouter.Numeric.Order

/-! # From PTX scores to the two cuts in the real rule

A group score is an extremum over a fixed family of pairs. Comparing the
two extrema never requires the optimizing pair to be unchanged. -/

namespace Lachesis.Router
open Front Lachesis.Float

namespace Numeric

private theorem ahead_le {s : Nat → Nat} {i j : Nat}
    (h : Ahead s i j) (hi : s i < 2^32 ∧ (f32.ex false (s i)).fin = true)
    (hj : s j < 2^32 ∧ (f32.ex false (s j)).fin = true) : value (s j) ≤ value (s i) := by
  rcases h with he|⟨he,-⟩
  · exact of_key hj hi he.le
  rw [he]

private theorem group_max (q : Nat → ℝ) (h : Nat) : ∃ u, GroupValue q h u := by
  let r := Finset.range (32*h+32)
  let ps := (r ×ˢ r).filter (fun p => p.1/32 = h ∧ p.2/32 = h ∧ p.1 ≠ p.2)
  have hp : ∀ i j, (i,j) ∈ ps ↔ i/32 = h ∧ j/32 = h ∧ i ≠ j := by
    intro i j
    simp only [ps,r,Finset.mem_filter,Finset.mem_product,Finset.mem_range]
    omega
  have he : ps.Nonempty := ⟨(32*h,32*h+1),(hp _ _).mpr (by omega)⟩
  obtain ⟨⟨i,j⟩,hm,hu⟩ := ps.exists_max_image (fun p => q p.1 + q p.2) he
  obtain ⟨hi,hj,hne⟩ := (hp i j).mp hm
  refine ⟨q i + q j,⟨i,j,hi,hj,hne,rfl⟩,?_⟩
  rintro _ ⟨a,b,ha,hb,hab,rfl⟩
  exact hu (a,b) ((hp _ _).mpr ⟨ha,hb,hab⟩)

/-- Taking the best two distinct indices maximizes the sum. -/
private theorem pair_best {s : Nat → Nat} {h i j : Nat}
    (hb : Best 2 (fun e => e / 32 = h) s [i,j])
    (hf : ∀ e, e / 32 = h → s e < 2^32 ∧ (f32.ex false (s e)).fin = true) :
    GroupValue (fun e => value (s e)) h (value (s i) + value (s j)) := by
  have hi : i/32 = h := hb.valid i (by simp)
  have hj : j/32 = h := hb.valid j (by simp)
  have hij : i ≠ j := by simpa using hb.distinct
  have hji := ahead_le ((List.pairwise_cons.mp hb.order).1 j (by simp)) (hf i hi) (hf j hj)
  have hle : ∀ a, a/32 = h → a ≠ i → value (s a) ≤ value (s j) := by
    intro a ha hai
    by_cases haj : a = j
    · rw [haj]
    exact ahead_le (hb.cut j (by simp) a ha (by simp [hai,haj])) (hf j hj) (hf a ha)
  refine ⟨⟨i,j,hi,hj,hij,rfl⟩,?_⟩
  rintro _ ⟨a,b,ha,hb',hab,rfl⟩
  by_cases hai : a = i
  · subst a
    exact add_le_add le_rfl (hle b hb' hab.symm)
  by_cases hbi : b = i
  · subst b
    rw [add_comm]
    exact add_le_add le_rfl (hle a ha hai)
  exact add_le_add ((hle a ha hai).trans hji) (hle b hb' hbi)

private theorem compare_max {q r : Nat → ℝ} {h : Nat} {x y d : ℝ}
    (hq : GroupValue q h x) (hr : GroupValue r h y)
    (he : ∀ i, i/32 = h → q i ≤ r i + d) : x ≤ y + 2*d := by
  obtain ⟨i,j,hi,hj,hne,rfl⟩ := hq.1
  have hu : r i + r j ≤ y := hr.2 ⟨i,j,hi,hj,hne,rfl⟩
  linarith only [hu,he i hi,he j hj]

private theorem group_error {s : Nat → Nat} {q : Nat → ℝ} {h i j z : Nat} {u D : ℝ}
    (hh : h < 8) (hb : Best 2 (fun e => e / 32 = h) s [i,j]) (hp : Plus (s i) (s j) z)
    (hu : GroupValue q h u)
    (hf : ∀ e < 256, s e < 2^32 ∧ (f32.ex false (s e)).fin = true)
    (hm : ∀ e < 256, |value (s e)| ≤ 20)
    (he : ∀ e < 256, |value (s e) - q e| ≤ D + 247/1000000) :
    |value z - u| ≤ 2*(D+1/4000) := by
  have hs := pair_best hb (fun e hel => hf e (by omega))
  have h₁ := compare_max (d:=D+247/1000000) hu hs (by
    intro e hel
    have hlo := (abs_le.mp (he e (by omega))).1
    linarith only [hlo])
  have h₂ := compare_max (d:=D+247/1000000) hs hu (by
    intro e hel
    have hhi := (abs_le.mp (he e (by omega))).2
    linarith only [hhi])
  have hi : i/32 = h := hb.valid i (by simp)
  have hj : j/32 = h := hb.valid j (by simp)
  have hi' : i < 256 := by omega
  have hj' : j < 256 := by omega
  have hv : |value (s i) + value (s j)| ≤ 20 + 20 :=
    (abs_add_le _ _).trans (add_le_add (hm i hi') (hm j hj'))
  obtain ⟨-,hz⟩ := AllReduce.Bound.add hp (hf _ hi').2 (hf _ hj').2 (hv.trans (by norm_num))
  change |value z - (value (s i) + value (s j))| ≤ |value (s i) + value (s j)| / 2^24 + 6.01/2^126 at hz
  obtain ⟨h₃,h₄⟩ := abs_le.mp hz
  exact abs_le.mpr ⟨by linarith only [h₁,h₃,hv],by linarith only [h₂,h₄,hv]⟩

end Numeric

open Numeric

theorem Regular.margin {g : Gate} {k : KLaunch} {t : Nat} {v b s sums : Nat → Nat}
    {groups winners : List Nat} (hr : Regular g k t)
    (hs : ∀ e < 256, Score (logit g k t e) (bias k e) (v e) (b e) (s e))
    (ht : ∀ h < 8, ∃ i j, Best 2 (fun e => e / 32 = h) s [i, j] ∧ Plus (s i) (s j) (sums h))
    (hg : Best 4 (· < 8) sums groups) (hw : Best 8 (fun e => e / 32 ∈ groups) s winners) :
    Margin g k t b groups winners := by
  dsimp only [Margin]
  intro hb
  have bound := fun e (he : e < 256) =>
    (hs e he).bounds (hr e he).1 (hr e he).2.1 (hr e he).2.2
  have hf : ∀ e < 256, s e < 2^32 ∧ (f32.ex false (s e)).fin = true :=
    fun e he => ⟨(bound e he).1.1,(bound e he).1.2.1⟩
  have hs' := fun e (he : e < 256) => (bound e he).2 (hb e he)
  choose u hu using group_max (exactScore g k t)
  refine ⟨fun e he => (hs' e he).1, u,fun h _ => hu h,?_⟩
  intro D hD
  have he : ∀ e < 256, |value (s e) - exactScore g k t e| ≤ D + 247/1000000 :=
    fun e hel => (hs' e hel).2.2.trans (add_le_add (hD e hel) le_rfl)
  have hsum : ∀ h < 8, (sums h < 2^32 ∧ (f32.ex false (sums h)).fin = true) ∧
      |value (sums h) - u h| ≤ 2*(D+1/4000) := by
    intro h hh
    obtain ⟨i,j,hij,hp⟩ := ht h hh
    have hi : i/32 = h := hij.valid i (by simp)
    have hj : j/32 = h := hij.valid j (by simp)
    exact ⟨hp.group (bound i (by omega)).1 (bound j (by omega)).1,
      group_error hh hij hp (hu h) hf (fun e hel => (hs' e hel).2.1) he⟩
  constructor
  · intro h hh j hj hne
    have hv := hg.valid h hh
    have hle := ahead_le (hg.cut h hh j hj hne) (hsum h hv).1 (hsum j hj).1
    linarith only [hle,(abs_le.mp (hsum h hv).2).2,(abs_le.mp (hsum j hj).2).1]
  · intro i hi j hj hmem hne
    have hv : i < 256 := by
      have : i/32 < 8 := hg.valid _ (hw.valid i hi)
      omega
    have hle := ahead_le (hw.cut i hi j hmem hne) (hf i hv) (hf j hj)
    linarith only [hle,(abs_le.mp (he i hv)).2,(abs_le.mp (he j hj)).1]

#print axioms Regular.score
#print axioms Plus.group
#print axioms Regular.margin

end Lachesis.Router
