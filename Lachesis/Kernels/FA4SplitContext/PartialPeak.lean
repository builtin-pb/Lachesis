import Kernels.FA4SplitContext.PartialCorrection
import Kernels.FA4SplitContext.PartialProbability
import Kernels.FA4SplitContext.PartialInterval

/-! # The two maximum paths in the 64-score softmax loop

Repeating the list of 64 words preserves its set of candidates exactly.
This lets the causal kernel's threshold and center proofs apply on both
paths, with the present kernel's larger QK charge. -/

namespace Lachesis.FA4SplitContext.Partial
set_option maxRecDepth 4096
open Finset
open FA4Causal (Score Scores Opens Moves Weighs Shifted negInf value words)
open FA4Causal.Near (Move)
open Lachesis.Float (f32)
local notation "v[" x "]" => value f32 x
variable {B z κ M : ℝ} {s n b r c d a old α : Nat} {t : Nat → ℝ}
    {V x p h : Nat → Nat}

def twice (x : Nat → Nat) (i : Nat) := x (i%64)

theorem candidates (x : Nat → Nat) : words (twice x) = {w | ∃ i < 64, w = x i} := by
  ext w
  constructor
  · rintro ⟨i,_,rfl⟩
    exact ⟨i%64,Nat.mod_lt _ (by decide),rfl⟩
  rintro ⟨i,hi,rfl⟩
  exact ⟨i,by omega,by rw [twice,Nat.mod_eq_of_lt hi]⟩

structure Keyed (s n b : Nat) (t : Nat → ℝ) (κ : ℝ) (x : Nat → Nat) : Prop where
  live : ∀ i < 64, b+i < n → Score s κ (x i) ∧ |v[s]*v[x i]-t (b+i)| ≤ 120/2^24*κ
  masked : ∀ i < 64, n ≤ b+i → x i = negInf

structure Peak (s n b : Nat) (t : Nat → ℝ) (κ : ℝ) (x : Nat → Nat) (r c : Nat) : Prop where
  score : Score s κ r
  kept : ∃ i ∈ Ico b n, |v[s]*v[r]-t i| ≤ 120/2^24*κ
  gap : ∀ i < 64, b+i < n → v[s]*v[x i]-v[s]*v[r] ≤ 8.0001
  offset : Shifted s r c

theorem Keyed.scores (k : Keyed s n b t κ x) :
    Scores s κ (twice x) (fun i => b+i%64 < n) := by
  intro i _
  have h := Nat.mod_lt i (by decide : 0 < 64)
  exact ⟨fun good => (k.live _ h good).1,fun bad => k.masked _ h (not_lt.mp bad)⟩

theorem Keyed.kept (k : Keyed s n b t κ x)
    (new : ∃ i < 128, b+i%64 < n ∧ r = twice x i) :
    ∃ j ∈ Ico b n, |v[s]*v[r]-t j| ≤ 120/2^24*κ := by
  obtain ⟨i,_,live,rfl⟩ := new
  exact ⟨_,mem_Ico.mpr ⟨Nat.le_add_right _ _,live⟩,
    (k.live _ (Nat.mod_lt _ (by decide)) live).2⟩

theorem Keyed.first (k : Keyed s n b t κ x) (pos : (f32.ex false s).pos)
    (active : b < n) (op : Opens s (twice x) r c) : Peak s n b t κ x r c := by
  obtain ⟨score,attained,gap,shift⟩ := (op.first pos k.scores).1 ⟨0,by decide,by simpa⟩
  refine ⟨score,k.kept attained,?_,shift⟩
  intro i hi
  simpa only [twice,Nat.mod_eq_of_lt hi] using gap i (by omega)

theorem Keyed.next (k : Keyed s n b t κ x) (pos : (f32.ex false s).pos) (hu : κ ≤ 1024)
    (prev : After t V s n (b+64) z κ M old d a) (op : Moves s (twice x) old r α c) :
    Peak s n b t κ x r c ∧ Factor α ∧ Move (v[s]*v[r]-v[s]*v[old]) (max v[α] 0) := by
  obtain ⟨score,hit,fin,move,lower,gap,shift⟩ :=
    op.next pos (hu.trans (by norm_num)) k.scores prev.reference
  refine ⟨⟨score,?_,?_,shift⟩,⟨fin,?_,move.le⟩,move⟩
  · rcases hit with rfl|hit
    · obtain ⟨i,hi,err⟩ := prev.attained
      rw [mem_Ico] at hi
      exact ⟨i,mem_Ico.mpr ⟨by omega,hi.2⟩,err⟩
    exact k.kept hit
  · intro i hi
    simpa only [twice,Nat.mod_eq_of_lt hi] using gap i (by omega)
  rcases lower with lo|⟨lo,_⟩
  · exact le_trans (by norm_num) lo
  exact lo

theorem Peak.weights (top : Peak s n b t κ x r c) (k : Keyed s n b t κ x)
    (pos : (f32.ex false s).pos) (hk : 0 ≤ κ) (hu : κ ≤ 1024)
    (op : ∀ i < 64, Weighs s c (x i) (p i) (h i)) :
    ∀ i < 64, Probability κ (v[s]*v[r]) (unscaled t n (b+i)) (p i) (h i) := by
  intro i hi
  unfold unscaled
  split
  · next live =>
      obtain ⟨score,err⟩ := k.live i hi live
      exact probability pos hk hu top.score top.offset score err (top.gap i hi live) (op i hi)
  next pad =>
    have h := op i hi
    rw [k.masked _ hi (not_lt.mp pad)] at h
    exact masked pos (top.offset.error pos top.score.fin top.score.scaled (hu.trans (by norm_num))).1 h

end Lachesis.FA4SplitContext.Partial
