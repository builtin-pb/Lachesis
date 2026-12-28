import Kernels.MoeGemmSecond.Paths

/-! # Where a thread may wait for ever, and in what order threads come there -/

namespace Lachesis.MoeGemmSecond
open Front Exec GemmListener.Ring

variable {k : KLaunch} {d : KDecoded}

/-! ## A time for each entry -/

/-- When a thread of warp `w` in block `c` comes to an entry: a step's copies, its scales, the relay, its products, and after a tile's last step the rounds that store the tile. -/
def tau (k : KLaunch) (c w : Nat) (y : Entry) : Nat :=
  if y.ph = 0 then y.n else if y.ph = 1 then 100 + (if w ≤ 2 then 1000 * (y.n / 64) + (if w = 0 then 0 else if w = 1 then 200 - 50 * (c % 2) else 100) + y.n % 64 else 1000 * (16 * (y.n / 64 / 8) + 15) + 300 + 64 * (y.n / 64 % 8) + y.n % 64)
  else 1000 * (16 * its k c + 100) + y.n

/-- How far an entry's number goes. -/
theorem num_le {c w : Nat} {e : Prop} [Decidable e] {y : Entry} (hy : y ∈ prog k c w e) (hw : w < 8) : y.ph = 0 ∧ y.n ≤ 60 ∨ y.ph = 1 ∧ (w ≤ 2 ∧ y.n / 64 < 16 * its k c + 16 + 1 ∨ 3 < w ∧ y.n / 64 ≤ 8 * its k c) ∨ y.ph = 2 ∧ y.n ≤ 3 := by
  have rng {K g : Nat} {F : List Entry} (h : ∀ K, Span K (K + 64 * g) (K + 64 * (g + 1)) F) (hp : y.ph = 1) (hy : y ∈ F) : 64 * g ≤ y.n ∧ y.n < 64 * (g + 1) := by
    have := (h 0).2 y hy
    simp only [Entry.key, Nat.mul_zero, Nat.zero_add] at this; exact this
  cases has k c w e hy with
  | start h =>
    have h1 := bS c w e y h
    have h2 := (spanStart c w 1000 e).2 y h
    unfold Entry.key at h2; rw [h1.1] at h2
    exact .inl ⟨h1.1, by omega⟩
  | elect _ h | electR _ _ h => subst h; exact .inl ⟨rfl, by simp only; omega⟩
  | step0 hw0 _ hg h => have := rng (K := 0) (fun K => span0 k c K _) (b0 k c _ y h).1 h; exact .inr (.inl ⟨(b0 k c _ y h).1, .inl ⟨by omega, by omega⟩⟩)
  | drain0 _ _ h =>
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 h
    have := List.mem_range.1 hi
    exact .inr (.inl ⟨rfl, .inl ⟨by omega, by simp only; omega⟩⟩)
  | stepR _ _ _ _ h =>
    unfold stepR at h; simp at h
    rcases h with rfl | rfl | rfl <;> exact .inr (.inl ⟨rfl, .inl ⟨by omega, by simp only; omega⟩⟩)
  | step1 hw1 _ hg h => have := rng (K := 0) (fun K => span1 K e _) (b1 e _ y h).1 h; exact .inr (.inl ⟨(b1 e _ y h).1, .inl ⟨by omega, by omega⟩⟩)
  | drain1 _ _ h =>
    unfold tail1 at h; simp at h
    rcases h with rfl | rfl <;> exact .inr (.inl ⟨rfl, .inl ⟨by omega, by simp only; omega⟩⟩)
  | drain3 _ h => subst h; exact .inr (.inl ⟨rfl, .inr ⟨by omega, by simp only; omega⟩⟩)
  | step2 _ hg h => have := rng (K := 0) (fun K => span2 c K _) (b2 c _ y h).1 h; exact .inr (.inl ⟨(b2 c _ y h).1, .inl ⟨by omega, by omega⟩⟩)
  | ptr _ h => subst h; exact .inl ⟨rfl, by simp only; omega⟩
  | step3 hw3 hr h => have := rng (K := 0) (fun K => span3 k c w K e _) (b3 k c w e _ y h).1 h; exact .inr (.inl ⟨(b3 k c w e _ y h).1, .inr ⟨hw3, by omega⟩⟩)
  | @fin m h =>
    have h1 := bF w m y h
    unfold fin at h
    refine .inr (.inr ⟨h1.1, ?_⟩)
    rcases List.mem_append.1 h with h | h
    · simp at h; rcases h with rfl | rfl | rfl <;> (simp only; omega)
    · split at h
      · simp at h; subst h; simp only; omega
      · cases h

/-- **Times go up along a thread.** -/
theorem tau_lt {c w : Nat} {e e' : Prop} [Decidable e] [Decidable e'] {y y' : Entry} (hy : y ∈ prog k c w e) (hy' : y' ∈ prog k c w e') (hw : w < 8) (h : y.at_ k c < y'.at_ k c) : tau k c w y < tau k c w y' := by
  have h1 := num_le hy hw; have h2 := num_le hy' hw
  have hp : 64 * (16 * its k c) + 6400 ≤ past k c := by unfold past; omega
  unfold Entry.at_ Entry.key at h
  unfold tau
  rcases h1 with ⟨p1, n1⟩ | ⟨p1, n1⟩ | ⟨p1, n1⟩ <;> rcases h2 with ⟨p2, n2⟩ | ⟨p2, n2⟩ | ⟨p2, n2⟩ <;> rw [p1, p2] at h <;> simp only [p1, p2, ↓reduceIte, one_ne_zero, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, OfNat.zero_ne_ofNat] <;> (try omega)
  · split
    · split <;> (try split) <;> omega
    · omega
  · split
    · split <;> (try split) <;> omega
    · omega
end Lachesis.MoeGemmSecond
