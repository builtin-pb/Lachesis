import Kernels.MoeGemmSecond.Count

/-! # What each step has a thread do, and where in it -/

namespace Lachesis.MoeGemmSecond
open Front

section
variable (k : KLaunch) (c w : Nat) (e : Prop)

/-- What an entry of step `g` of the lane that has the copies made is. -/
def B0 (g : Nat) (y : Entry) : Prop := y.ph = 1 ∧ match y.act with
  | .wait o q rd s => q = odd (g / 8) ∧ rd = .relaxed ∧ s = .cluster ∧ ((y.n = 64 * g ∧ o = emptyAt (g % 8)) ∨ (y.n = 64 * g + 2 ∧ o = fullAt (g % 8)))
  | .fence f => (y.n = 64 * g + 3 ∧ f = .thread .acquire .cluster) ∨ (y.n = 64 * g + 4 ∧ g % 4 = 0 ∧ f = .proxy (.sp .shared))
  | .load n o c' o' _ => (y.n = 64 * g + 5 ∧ g % 4 = 0 ∧ n = 512 ∧ o = sfaAt (g % 8) ∧ c' = c ∧ o' = sfAt (g % 8)) ∨ (y.n = 64 * g + 6 ∧ g % 4 = 0 ∧ n = 512 ∧ o = sfbAt (g % 8) ∧ c' = c ∧ o' = sfAt (g % 8)) ∨
      (y.n = 64 * g + 8 ∧ n = 8192 ∧ o = tokAt (g % 8) ∧ c' = c ∧ o' = fullAt (g % 8)) ∨ (y.n = 64 * g + 9 ∧ n = 16384 ∧ o = wtAt (g % 8) ∧ c' = c ∧ o' = fullAt (g % 8))
  | .arrive c' o tx wr s => c' = c ∧ ((y.n = 64 * g + 7 ∧ o = sfAt (g % 8) ∧ tx = (if g % 4 = 0 then 1024 else 0) ∧ wr = .release ∧ s = .cta) ∨ (y.n = 64 * g + 10 ∧ o = fullAt (g % 8) ∧ tx = 24576 ∧ wr = .relaxed ∧ s = .cluster))
  | _ => False

/-- What one of the warp that multiplies is, but for its meetings. -/
def B1 (g : Nat) (y : Entry) : Prop := y.ph = 1 ∧ match y.act with
  | .wait o q rd s => rd = .relaxed ∧ s = .cluster ∧ ((y.n = 64 * g ∧ g % 16 = 0 ∧ o = temptyAt (g / 16 % 2) ∧ q = odd (g / 16 / 2)) ∨ (y.n = 64 * g + 5 ∧ o = fullAt (g % 8) ∧ q = odd (g / 8 + 1)))
  | .fence f => (y.n = 64 * g + 2 ∧ g % 16 = 0 ∧ f = .tcAfter) ∨ (y.n = 64 * g + 6 ∧ f = .thread .acquire .cluster) ∨ (y.n = 64 * g + 7 ∧ f = .tcAfter)
  | .cp o col => e ∧ g % 4 = 0 ∧ ((y.n = 64 * g + 9 ∧ o = sfaAt (g % 8) ∧ col = 256) ∨ (y.n = 64 * g + 10 ∧ o = sfbAt (g % 8) ∧ col = 260))
  | .mma s a acc _ => e ∧ s = g % 8 ∧ a = g / 16 % 2 ∧ ((y.n = 64 * g + 13 ∧ acc = decide (g % 16 ≠ 0)) ∨ ((y.n = 64 * g + 14 ∨ y.n = 64 * g + 15 ∨ y.n = 64 * g + 16) ∧ acc = true))
  | .commit o => e ∧ ((y.n = 64 * g + 19 ∧ o = emptyAt (g % 8)) ∨ (y.n = 64 * g + 21 ∧ g % 16 = 15 ∧ o = tfullAt (g / 16 % 2)))
  | .wbar _ => (y.n = 64 * g + 11 ∨ y.n = 64 * g + 17 ∨ y.n = 64 * g + 22)
  | .shfl .. | .elect .. => True
  | _ => False

/-- Each relay step of the elected lane of the second block. -/
def BR (g : Nat) (y : Entry) : Prop := y.ph = 1 ∧ match y.act with
  | .wait o q rd s => y.n = 64 * g + 5 ∧ o = fullAt (g % 8) ∧ q = odd (g / 8 + 1) ∧ rd = .acquire ∧ s = .cta
  | .fence f => y.n = 64 * g + 6 ∧ f = .restricted (.sharedCta false)
  | .arrive c' o tx wr s => y.n = 64 * g + 7 ∧ c' = ld c ∧ o = fullAt (g % 8) ∧ tx = 0 ∧ wr = .relaxed ∧ s = .cluster
  | _ => False

/-- What one of the warp that turns the scales is. -/
def B2 (g : Nat) (y : Entry) : Prop := y.ph = 1 ∧ match y.act with
  | .wait o q rd s => y.n = 64 * g ∧ o = sfAt (g % 8) ∧ q = odd (g / 8 + 1) ∧ rd = .acquire ∧ s = .cta
  | .ld o => g % 4 = 0 ∧ ((∃ j < 4, y.n = 64 * g + 1 + j ∧ o = fun q => sfaAt (g % 8) + 128 * j + 4 * q) ∨ ∃ j < 4, y.n = 64 * g + 7 + j ∧ o = fun q => sfbAt (g % 8) + 128 * j + 4 * q)
  | .stv o => g % 4 = 0 ∧ ((y.n = 64 * g + 6 ∧ o = fun q => sfaAt (g % 8) + 16 * q) ∨ (y.n = 64 * g + 12 ∧ o = fun q => sfbAt (g % 8) + 16 * q))
  | .wbar _ => g % 4 = 0 ∧ (y.n = 64 * g + 5 ∨ y.n = 64 * g + 11)
  | .fence f => (y.n = 64 * g + 13 ∧ f = .proxy (.sp .shared)) ∨ (y.n = 64 * g + 14 ∧ f = .restricted (.sharedCta false))
  | .arrive c' o tx wr s => y.n = 64 * g + 15 ∧ c' = c ∧ o = fullAt (g % 8) ∧ tx = 0 ∧ wr = .relaxed ∧ s = .cluster
  | _ => False

/-- What one of a warp that stores is. -/
def B3 (r : Nat) (y : Entry) : Prop := y.ph = 1 ∧ match y.act with
  | .wait o q rd s => y.n = 64 * r ∧ r % 8 = 0 ∧ o = tfullAt (r / 8 % 2) ∧ q = odd (r / 8 / 2 + 1) ∧ rd = .relaxed ∧ s = .cluster
  | .fence f => (y.n = 64 * r + 2 ∧ r % 8 = 0 ∧ f = .tcAfter) ∨ (y.n = 64 * r + 4 ∧ w = 4 ∧ f = .proxy (.sp .shared)) ∨ (y.n = 64 * r + 13 ∧ r % 8 = 7 ∧ f = .tcBefore) ∨ (y.n = 64 * r + 16 ∧ f = .proxy (.sp .shared))
  | .waitRead n => n = 1 ∧ y.n = 64 * r + 3 ∧ w = 4
  | .bar _ eight => eight = true ∧ (y.n = 64 * r + 5 ∨ y.n = 64 * r + 17)
  | .tcld _ A => (y.n = 64 * r + 6 ∧ A = (w - 4) * 2 ^ 21 + 128 * (r / 8 % 2) + 16 * (r % 8)) ∨ (y.n = 64 * r + 7 ∧ A = (w - 4) * 2 ^ 21 + 128 * (r / 8 % 2) + 16 * (r % 8) + 2 ^ 20) ∨
      (y.n = 64 * r + 10 ∧ A = (w - 4) * 2 ^ 21 + 128 * (r / 8 % 2) + 16 * (r % 8) + 8) ∨ (y.n = 64 * r + 11 ∧ A = (w - 4) * 2 ^ 21 + 128 * (r / 8 % 2) + 16 * (r % 8) + 8 + 2 ^ 20)
  | .tcwait _ => y.n = 64 * r + 8 ∨ y.n = 64 * r + 12
  | .stmat _ o => (y.n = 64 * r + 9 ∧ o = fun l => 4096 * (r % 8 % 2) + rowAt w l) ∨ (y.n = 64 * r + 15 ∧ o = fun l => 4096 * (r % 8 % 2) + 1024 + rowAt w l)
  | .arrive c' o tx wr s => y.n = 64 * r + 14 ∧ r % 8 = 7 ∧ c' = ld c ∧ o = temptyAt (r / 8 % 2) ∧ tx = 0 ∧ wr = .relaxed ∧ s = .cluster
  | .store o X Y => w = 4 ∧ e ∧ ((y.n = 64 * r + 19 ∧ o = 4096 * (r % 8 % 2) ∧ X = tileX k (c + 148 * (r / 8))) ∨ (y.n = 64 * r + 20 ∧ o = 4096 * (r % 8 % 2) + 2048 ∧ X = tileX k (c + 148 * (r / 8)) + 64)) ∧ Y = tileY k (c + 148 * (r / 8)) + 16 * (r % 8)
  | .commitG => w = 4 ∧ e ∧ y.n = 64 * r + 21
  | .wbar _ => y.n = 64 * r + 22
  | .elect .. => True
  | _ => False

/-- What an entry before the loops is, but for the warp's meetings. -/
def BS (y : Entry) : Prop := y.ph = 0 ∧ match y.act with
  | .init o cnt => w = 1 ∧ e ∧ (∃ i < 30, y.n = 4 + i ∧ (inits c)[i]? = some (o, cnt))
  | .fence f => w = 1 ∧ e ∧ y.n = 40 ∧ f = .restricted .mbarInit
  | .alloc _ => w = 2 ∧ y.n = 3
  | .clu .. | .shfl .. => True
  | .elect .. => w = 1
  | _ => False
def BF (y : Entry) : Prop := y.ph = 2 ∧ match y.act with
  | .dealloc _ => w = 0 ∧ y.n = 3
  | .bar _ eight => eight = false ∧ y.n = 0
  | .clu .. => True
  | _ => False

variable [Decidable e]
theorem b0 (g : Nat) : ∀ y ∈ step0 k c g, B0 c g y := by
  unfold step0; by_cases h : g % 4 = 0 <;> simp [B0, h]
theorem bR (g : Nat) : ∀ y ∈ stepR c g, BR c g y := by simp [stepR, BR]
theorem b1 (g : Nat) : ∀ y ∈ step1 e g, B1 e g y := by
  unfold step1 step1b
  simp only [List.forall_mem_append]
  refine ⟨all_if (fun _ => by simp [B1, *]) (by simp), ⟨⟨⟨⟨⟨⟨by simp [B1], all_if (fun _ => all_only fun _ => by simp [B1, *]) (by simp)⟩, by simp [B1]⟩, all_only fun _ => by simp [B1, *]⟩, by simp [B1]⟩, all_only fun _ => by simp [B1, *]⟩, all_if (fun _ => List.forall_mem_cons.2 ⟨by simp [B1], all_only fun _ => by simp [B1, *]⟩) (by simp)⟩, by simp [B1]⟩
theorem b2 (g : Nat) : ∀ y ∈ step2 c g, B2 c g y := by
  unfold step2
  refine List.forall_mem_cons.2 ⟨by simp [B2], List.forall_mem_append.2 ⟨all_if (fun h => ?_) (by simp), by simp [B2]⟩⟩
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, B2, h, true_and]
  refine ⟨.inl ⟨0, ?_⟩, .inl ⟨1, ?_⟩, .inl ⟨2, ?_⟩, .inl ⟨3, ?_⟩, ?_, ?_, .inr ⟨0, ?_⟩, .inr ⟨1, ?_⟩, .inr ⟨2, ?_⟩, .inr ⟨3, ?_⟩, ?_, ?_⟩ <;> simp
theorem b3 (r : Nat) : ∀ y ∈ step3 k c w e r, B3 k c w e r y := by
  unfold step3
  simp only [List.forall_mem_append]
  refine ⟨⟨⟨⟨⟨⟨all_if (fun _ => by simp [B3, *]) (by simp), all_if (fun _ => by simp [B3, *]) (by simp)⟩, by simp [B3]⟩, all_if (fun _ => by simp [B3, *]) (by simp)⟩, by simp [B3]⟩, all_if (fun hw => List.forall_mem_cons.2 ⟨by simp [B3], all_only fun _ => by simp [B3, *]⟩) (by simp)⟩, by simp [B3]⟩
theorem bS : ∀ y ∈ start c w e, BS c w e y := by
  unfold start
  simp only [List.forall_mem_append]
  refine ⟨⟨⟨by simp [BS], all_if (fun hw => ?_) (by simp)⟩, all_if (fun _ => by simp [BS, *]) (by simp)⟩, by simp [BS]⟩
  subst hw
  refine List.forall_mem_cons.2 ⟨by simp [BS], all_only fun he => List.forall_mem_append.2 ⟨fun y hy => ?_, by simp [BS, he]⟩⟩
  obtain ⟨⟨p, i⟩, hi, rfl⟩ := List.mem_map.1 hy
  have := List.mem_zipIdx_iff_getElem?.1 hi
  exact ⟨rfl, rfl, he, i, by have := (List.getElem?_eq_some_iff.1 this).1; exact this, rfl, this⟩
theorem bF (m : Nat) : ∀ y ∈ fin w m, BF w y := by
  unfold fin; exact List.forall_mem_append.2 ⟨by simp [BF], all_if (fun _ => by simp [BF, *]) (by simp)⟩

theorem rowAt_le {w q : Nat} (hq : q < 32) : rowAt w q + 16 ≤ 3072 ∧ rowAt w q % 16 = 0 := by
  have : ((4 * (w % 2) + q / 8) ^^^ (q % 8)) < 2 ^ 3 := Nat.xor_lt_two_pow (by omega) (by omega)
  unfold rowAt; omega

/-- A barrier's offset. -/
def Bar (o : Nat) : Prop := o % 8 = 0 ∧ 212992 ≤ o ∧ o < 213216

theorem init_offsets {c : Nat} {p : Nat × Nat} (h : p ∈ inits c) : p.1 % 8 = 0 ∧ 212992 ≤ p.1 ∧ p.1 + 8 ≤ 213232 := by
  suffices ∀ p ∈ inits c, p.1 % 8 = 0 ∧ 212992 ≤ p.1 ∧ p.1 + 8 ≤ 213232 from this p h
  by_cases hc : c % 2 = 0 <;> simp only [inits, hc, ↓reduceIte] <;> decide

/-- Where an entry's accesses of shared memory lie. -/
def Off (y : Entry) : Prop := match y.act with
  | .stmat _ o => ∀ l < 32, o l + 16 ≤ 8192 ∧ o l % 16 = 0
  | .ld o => ∀ l < 32, 204800 ≤ o l ∧ o l + 4 ≤ 212992
  | .stv o => ∀ l < 32, 204800 ≤ o l ∧ o l + 16 ≤ 212992
  | .load n o c' o' _ => 8192 ≤ o ∧ o + n ≤ 212992 ∧ Bar o' ∧ ld c' = ld c
  | .store o _ _ => o + 2048 ≤ 8192
  | .cp o _ => 204800 ≤ o ∧ o + 512 ≤ 212992
  | .mma s a _ _ => s < 8 ∧ a < 2
  | .init o cnt => (o, cnt) ∈ inits c
  | .wait o _ _ _ | .commit o => Bar o
  | .arrive c' o _ _ _ => Bar o ∧ ld c' = ld c
  | _ => True

theorem ld_idem (c : Nat) : ld (ld c) = ld c := by unfold ld; omega
theorem off_ok {y : Entry} (hy : y ∈ prog k c w e) : Off c y := by
  unfold Off
  cases has k c w e hy with
  | start h =>
    have := bS c w e y h; unfold BS at this
    split <;> simp_all
    obtain ⟨_, _, _, h⟩ := this.2.2.2; exact List.mem_of_getElem? h
  | elect hw h => subst hw h; trivial
  | step0 hw he hg h =>
    have := b0 k c _ y h; unfold B0 at this
    have hd := ld_idem c
    split <;> simp_all [Bar, emptyAt, sfAt, fullAt, sfaAt, sfbAt, tokAt, wtAt]
    all_goals first | omega | skip
    · rcases this.2 with h | h | h | h <;> simp_all <;> omega
  | stepR _ _ _ _ h =>
    have := bR c _ y h; unfold BR at this
    have hd := ld_idem c
    split <;> simp_all [Bar, fullAt] <;> omega
  | step1 hw hc hg h =>
    have := b1 e _ y h; unfold B1 at this
    split <;> simp_all [Bar, emptyAt, temptyAt, tfullAt, fullAt, sfaAt, sfbAt]
    all_goals first | omega | skip
  | step2 hw hg h =>
    have := b2 c _ y h; unfold B2 at this
    have hd := ld_idem c
    split <;> simp_all [Bar, sfAt, fullAt, sfaAt, sfbAt]
    all_goals first | omega | skip
    · rcases this.2.2 with ⟨j, hj, -, rfl⟩ | ⟨j, hj, -, rfl⟩ <;> intro l hl <;> dsimp only <;> omega
    · rcases this.2.2 with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> intro l hl <;> dsimp only <;> omega
  | step3 hw hr h =>
    have := b3 k c w e _ y h; unfold B3 at this
    have hd := ld_idem c
    split <;> simp_all [Bar, temptyAt, tfullAt]
    all_goals first | omega | skip
    · rcases this.2 with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> intro l hl <;> have := rowAt_le (w := w) hl <;> dsimp only <;> omega
  | fin h => have := bF w _ y h; unfold BF at this; split <;> simp_all
  | drain0 _ _ h =>
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 h
    have := List.mem_range.1 hi
    simp [Bar, emptyAt]; omega
  | drain1 _ _ h =>
    unfold tail1 at h; simp at h
    rcases h with rfl | rfl <;> simp [Bar, temptyAt] <;> omega
  | drain3 _ h | electR _ _ h => subst h; trivial
  | ptr _ h => subst h; trivial

/-- Where an entry stands, and so what it is. -/
inductive Stands (y : Entry) : Prop
  | start (h : BS c w e y)
  | elect (hw : w = 0) (h : y = ⟨0, 52, 5, .elect 170⟩)
  | s0 (hw : w = 0) (he : e) (g : Nat) (hg : g < 16 * its k c) (h : B0 c g y)
  | d0 (hw : w = 0) (he : e) (i : Nat) (hi : i < 8) (h : y = ⟨1, 64 * (16 * its k c + i), 6, .wait (emptyAt i) (odd (2 * its k c)) .relaxed .cluster⟩)
  | s1 (hw : w = 1) (hc : c % 2 = 0) (g : Nat) (hg : g < 16 * its k c) (h : B1 e g y)
  | d1 (hw : w = 1) (hc : c % 2 = 0) (j : Nat) (hj : j < 2) (h : y = ⟨1, 64 * (16 * (its k c + j)), 6 + 129 * its k c, .wait (temptyAt ((its k c + j) % 2)) (odd ((its k c + j) / 2)) .relaxed .cluster⟩)
  | eR (hw : w = 1) (hc : c % 2 = 1) (h : y = ⟨0, 52, 6, .elect 1088⟩)
  | sR (hw : w = 1) (hc : c % 2 = 1) (he : e) (g : Nat) (hg : g < 16 * its k c) (h : BR c g y)
  | d3 (hw : w = 4) (h : y = ⟨1, 64 * (8 * its k c), 5 + 12 * (8 * its k c), .waitRead 0⟩)
  | s2 (hw : w = 2) (g : Nat) (hg : g < 16 * its k c) (h : B2 c g y)
  | ptr (hw : 3 < w) (h : y = ⟨0, 60, 5, .ptr⟩)
  | s3 (hw : 3 < w) (r : Nat) (hr : r < 8 * its k c) (h : B3 k c w e r y)
  | fin (h : BF w y)
theorem stands {y : Entry} (hy : y ∈ prog k c w e) : Stands k c w e y := by
  cases has k c w e hy with
  | start h => exact .start (bS _ _ _ y h)
  | elect hw h => exact .elect hw h
  | step0 hw he hg h => exact .s0 hw he _ hg (b0 _ _ _ y h)
  | drain0 hw he h =>
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 h
    exact .d0 hw he i (List.mem_range.1 hi) rfl
  | step1 hw hc hg h => exact .s1 hw hc _ hg (b1 _ _ y h)
  | drain1 hw hc h =>
    unfold tail1 at h; simp at h
    rcases h with rfl | rfl
    · exact .d1 hw hc 0 (by decide) rfl
    · exact .d1 hw hc 1 (by decide) rfl
  | electR hw hc h => exact .eR hw hc h
  | stepR hw hc he hg h => exact .sR hw hc he _ hg (bR _ _ y h)
  | drain3 hw h => exact .d3 hw h
  | step2 hw hg h => exact .s2 hw _ hg (b2 _ _ y h)
  | ptr hw h => exact .ptr hw h
  | step3 hw hr h => exact .s3 hw _ hr (b3 _ _ _ _ _ y h)
  | fin h => exact .fin (bF _ _ y h)

/-! A step's entries are the trace's. -/
theorem in0 {g : Nat} (hw : w = 0) (he : e) (hg : g < 16 * its k c) {y : Entry} (h : y ∈ step0 k c g) : y ∈ prog k c w e := by
  unfold prog main only
  rw [ite_eq_left hw, ite_eq_left he]
  exact List.mem_append_right _ (.tail _ (List.mem_append_left _ (List.mem_append_left _ (mem_steps.2 ⟨g, Nat.zero_le _, by omega, h⟩))))
theorem in1 {g : Nat} (hw : w = 1) (hc : c % 2 = 0) (hg : g < 16 * its k c) {y : Entry} (h : y ∈ step1 e g) : y ∈ prog k c w e := by
  unfold prog main
  rw [ite_eq_right (by omega), ite_eq_left hw, ite_eq_left hc]
  exact List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ (mem_steps.2 ⟨g, Nat.zero_le _, by omega, h⟩)))
theorem inR {g : Nat} (hw : w = 1) (hc : c % 2 = 1) (he : e) (hg : g < 16 * its k c) {y : Entry} (h : y ∈ stepR c g) : y ∈ prog k c w e := by
  unfold prog main only
  rw [ite_eq_right (by omega), ite_eq_left hw, ite_eq_right (by omega), ite_eq_left he]
  exact List.mem_append_right _ (.tail _ (List.mem_append_left _ (mem_steps.2 ⟨g, Nat.zero_le _, by omega, h⟩)))
theorem in2 {g : Nat} (hw : w = 2) (hg : g < 16 * its k c) {y : Entry} (h : y ∈ step2 c g) : y ∈ prog k c w e := by
  unfold prog main
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left hw]
  exact List.mem_append_right _ (List.mem_append_left _ (mem_steps.2 ⟨g, Nat.zero_le _, by omega, h⟩))
theorem in3 {r : Nat} (hw : 3 < w) (hr : r < 8 * its k c) {y : Entry} (h : y ∈ step3 k c w e r) : y ∈ prog k c w e := by
  unfold prog main
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  exact List.mem_append_right _ (.tail _ (List.mem_append_left _ (List.mem_append_left _ (mem_steps.2 ⟨r, Nat.zero_le _, by omega, h⟩))))
end
end Lachesis.MoeGemmSecond
