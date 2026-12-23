import Proofs.Snapshot.Sampling.Trees.Pick

/-!
# The weight above a threshold is one function of it

The count adds in one order whatever it is asked: a thread its tokens one by one (`ran`), a warp by halving (`halved`), the warps one by
one (`chained`). So the weight it finds above `x` is `weight P x m`, near the exact one, no greater above a greater threshold.
-/
namespace Lachesis.Samp
open Targets.FiTopkToppSampling Lachesis.Float

variable (P : Nat → Nat) (x : Nat)

/-- What token `j` adds: its probability if above `x`, else 0. -/
def adds (j : Nat) : Nat := if Less x (P j) then P j else 0

/-- Thread `t`'s sum over its tokens of the first `i` chunks. -/
noncomputable def ran (t : Nat) : Nat → Nat
  | 0 => 0
  | i + 1 => fadd (fadd (fadd (fadd (ran t i) (adds P x (4096 * i + 4 * t))) (adds P x (4096 * i + 4 * t + 1))) (adds P x (4096 * i + 4 * t + 2)))
      (adds P x (4096 * i + 4 * t + 3))

/-- The sum over the `2 ^ s` threads from `t`, by halving. -/
noncomputable def halved (f : Nat → Nat) : Nat → Nat → Nat
  | 0, t => f t
  | s + 1, t => fadd (halved f s t) (halved f s (t + 2 ^ s))

/-- The sum of `g 0` to `g w`, one after another. -/
noncomputable def chained (g : Nat → Nat) : Nat → Nat
  | 0 => g 0
  | w + 1 => fadd (chained g w) (g (w + 1))

/-- The sum of `f` over the 1024 threads: each warp's by halving, then the warps' one by one. -/
noncomputable def whole (f : Nat → Nat) : Nat := chained (fun w => halved f 5 (32 * w)) 31

/-- **The weight the count finds above `x`** in the first `m` chunks. -/
noncomputable def weight (m : Nat) : Nat := whole fun t => ran P x t m

variable {P x} {f g f' g' : Nat → Nat} {t m w v y z : Nat}

theorem Plus.eq (h : Plus v y z) (hv : Pos v) (hy : Pos y) : z = fadd v y := by
  obtain ⟨ftz, h | h⟩ := h
  · exact (fadd_iff hv hy ftz).mp h
  · rw [fadd_comm hv hy]; exact (fadd_iff hy hv ftz).mp h

theorem Plus.fadd (hv : Pos v) (hy : Pos y) : Plus v y (fadd v y) := ⟨true, .inl ((fadd_iff hv hy true).mpr rfl)⟩

theorem halved_pos (h : ∀ t, Pos (f t)) : ∀ s t, Pos (halved f s t)
  | 0, t => h t
  | _ + 1, _ => fadd_pos ..

theorem chained_pos (h : ∀ w, Pos (g w)) : ∀ w, Pos (chained g w)
  | 0 => h 0
  | _ + 1 => fadd_pos ..

/-- Two positive floats, the first no greater: what the sums keep. -/
def Below (v w : Nat) : Prop := Pos v ∧ Pos w ∧ v ≤ w

theorem Below.fadd {v' w' : Nat} (h : Below v w) (h' : Below v' w') : Below (fadd v v') (fadd w w') :=
  ⟨fadd_pos .., fadd_pos .., fadd_mono h.1 h'.1 h.2.1 h'.2.1 h.2.2 h'.2.2⟩

theorem halved_below (h : ∀ t, Below (f t) (f' t)) : ∀ s t, Below (halved f s t) (halved f' s t)
  | 0, t => h t
  | s + 1, t => (halved_below h s t).fadd (halved_below h s _)

theorem chained_below (h : ∀ w, Below (g w) (g' w)) : ∀ w, Below (chained g w) (chained g' w)
  | 0 => h 0
  | w + 1 => (chained_below h w).fadd (h _)

theorem ran_pos (_ : ∀ j, P j < 2 ^ 32) (_ : Pos x) (t : Nat) : ∀ i, Pos (ran P x t i)
  | 0 => .zero
  | _ + 1 => fadd_pos ..

section
variable (floats : ∀ j, P j < 2 ^ 32)
include floats

theorem adds_pos (hx : Pos x) (j : Nat) : Pos (adds P x j) := by
  unfold adds; split
  · next h => exact (less_pos hx (floats j) h).1
  · exact .zero

/-- **A greater threshold leaves no more.** -/
theorem weight_mono (hx : Pos x) {x' : Nat} (hx' : Pos x') (le : x ≤ x') (m : Nat) : weight P x' m ≤ weight P x m := by
  have one : ∀ j, Below (adds P x' j) (adds P x j) := fun j => by
    refine ⟨adds_pos floats hx' j, adds_pos floats hx j, ?_⟩
    unfold adds
    by_cases h : Less x' (P j) = true
    · obtain ⟨p, lt⟩ := less_pos hx' (floats j) h
      rw [ite_eq_left h, ite_eq_left ((less_iff hx p).mpr (by omega))]
    · rw [ite_eq_right h]; exact Nat.zero_le _
  have threads : ∀ t i, Below (ran P x' t i) (ran P x t i) := fun t i => by
    induction i with
    | zero => exact ⟨.zero, .zero, le_rfl⟩
    | succ i ih => exact (((ih.fadd (one _)).fadd (one _)).fadd (one _)).fadd (one _)
  exact (chained_below (fun w => halved_below (threads · m) 5 _) 31).2.2

/-- Each thread's sum weighs its share. -/
theorem ran_weigh (hx : Pos x) (ht : t < 1024) (i : Nat) : Weigh P x (share (Finset.range (4096 * i)) t (t + 1)) (ran P x t i) := by
  induction i with
  | zero => simpa [share, ran] using Weigh.empty
  | succ i ih =>
    have a := adds_pos floats hx
    have one : ∀ j, Weigh P x {j} (adds P x j) := fun j => Weigh.one hx (floats j)
    exact (weighs (k := 0)).four ht ih (one _) (one _) (one _) (one _) (Plus.fadd (ran_pos floats hx t i) (a _)) (Plus.fadd (fadd_pos ..) (a _))
      (Plus.fadd (fadd_pos ..) (a _)) (Plus.fadd (fadd_pos ..) (a _))

omit floats in
/-- **The threads' sums, added so, weigh what they weigh together.** -/
theorem whole_weigh {D : Finset Nat} (pos : ∀ t, Pos (f t)) (h : ∀ t < 1024, Weigh P x (share D t (t + 1)) (f t)) : Weigh P x D (whole f) := by
  have T := (weighs (P := P) (x := x) (k := 0)).tree D
  have warp : ∀ s t, t < 1024 → t % 32 + 2 ^ s ≤ 32 → Weigh P x (share D t (t + 2 ^ s)) (halved f s t) := by
    intro s
    induction s with
    | zero => exact fun t ht _ => h t ht
    | succ s ih =>
      intro t ht le
      have two : 0 < 2 ^ s := Nat.two_pow_pos s
      rw [pow_succ] at le ⊢
      have := T.join (by omega) (by omega) (.inl (by omega)) (ih t ht (by omega)) (ih (t + 2 ^ s) (by omega) (by omega)) (Plus.fadd (halved_pos pos s t) (halved_pos pos s _))
      rwa [show t + 2 ^ s + 2 ^ s = t + 2 ^ s * 2 by omega] at this
  have warps : ∀ w < 32, Weigh P x (share D (32 * w) (32 * (w + 1))) (halved f 5 (32 * w)) := fun w hw => warp 5 _ (by omega) (by omega)
  have g : ∀ w, Pos (halved f 5 (32 * w)) := fun w => halved_pos pos 5 _
  have all : ∀ w < 32, Weigh P x (share D (32 * 0) (32 * (w + 1))) (chained (fun w => halved f 5 (32 * w)) w) := by
    intro w hw
    induction w with
    | zero => exact warps 0 hw
    | succ w ih => exact T.warps.join (Nat.zero_le _) (by omega) (.inl (by omega)) (ih (by omega)) (warps (w + 1) hw) (Plus.fadd (chained_pos g w) (g _))
  have := all 31 (by omega)
  rwa [show 32 * 0 = 0 from rfl, show 32 * (31 + 1) = 1024 from rfl, share_all] at this

/-- **The weight is near the exact one.** -/
theorem weight_weigh (hx : Pos x) (m : Nat) : Weigh P x (Finset.range (4096 * m)) (weight P x m) :=
  whole_weigh (fun t => ran_pos floats hx t m) fun _ ht => ran_weigh floats hx ht m

end

/-! ## The code's registers -/

/-- A thread's four additions. -/
theorem ran_next (floats : ∀ j, P j < 2 ^ 32) (hx : Pos x) {i v₁ v₂ v₃ v₄ m₀ m₁ m₂ m₃ : Nat} (h : v = ran P x t i)
    (h₀ : m₀ = adds P x (4096 * i + 4 * t)) (h₁ : m₁ = adds P x (4096 * i + 4 * t + 1)) (h₂ : m₂ = adds P x (4096 * i + 4 * t + 2))
    (h₃ : m₃ = adds P x (4096 * i + 4 * t + 3)) (s₀ : Plus v m₀ v₁) (s₁ : Plus v₁ m₁ v₂) (s₂ : Plus v₂ m₂ v₃) (s₃ : Plus v₃ m₃ v₄) :
    v₄ = ran P x t (i + 1) := by
  have a := adds_pos floats hx
  subst h h₀ h₁ h₂ h₃
  obtain rfl := s₀.eq (ran_pos floats hx t i) (a _)
  obtain rfl := s₁.eq (fadd_pos ..) (a _)
  obtain rfl := s₂.eq (fadd_pos ..) (a _)
  exact s₃.eq (fadd_pos ..) (a _)

/-- A warp's halving, in its lane 0. -/
theorem halved_eq {v₀ v₁ v₂ v₃ v₄ v₅ : Nat → Nat} (pos : ∀ t, Pos (f t)) (h : ∀ t, t / 32 = w → v₀ t = f t)
    (s₁ : ∀ t, t / 32 = w → t % 32 + 1 < 32 → Plus (v₀ t) (v₀ (t + 1) % 2 ^ 32) (v₁ t))
    (s₂ : ∀ t, t / 32 = w → t % 32 + 2 < 32 → Plus (v₁ t) (v₁ (t + 2) % 2 ^ 32) (v₂ t))
    (s₃ : ∀ t, t / 32 = w → t % 32 + 4 < 32 → Plus (v₂ t) (v₂ (t + 4) % 2 ^ 32) (v₃ t))
    (s₄ : ∀ t, t / 32 = w → t % 32 + 8 < 32 → Plus (v₃ t) (v₃ (t + 8) % 2 ^ 32) (v₄ t))
    (s₅ : ∀ t, t / 32 = w → t % 32 + 16 < 32 → Plus (v₄ t) (v₄ (t + 16) % 2 ^ 32) (v₅ t)) : v₅ (32 * w) = halved f 5 (32 * w) := by
  have next : ∀ s (v v' : Nat → Nat), (∀ t, t / 32 = w → t % 32 + 2 ^ s ≤ 32 → v t = halved f s t) →
      (∀ t, t / 32 = w → t % 32 + 2 ^ s < 32 → Plus (v t) (v (t + 2 ^ s) % 2 ^ 32) (v' t)) →
      ∀ t, t / 32 = w → t % 32 + 2 ^ (s + 1) ≤ 32 → v' t = halved f (s + 1) t := fun s v v' h st t ht lt => by
    have two : 0 < 2 ^ s := Nat.two_pow_pos s
    rw [pow_succ] at lt
    have a := st t ht (by omega)
    rw [h t ht (by omega), h (t + 2 ^ s) (by omega) (by omega), Nat.mod_eq_of_lt (halved_pos pos s _).lt] at a
    exact a.eq (halved_pos pos s t) (halved_pos pos s _)
  exact next 4 v₄ v₅ (next 3 v₃ v₄ (next 2 v₂ v₃ (next 1 v₁ v₂ (next 0 v₀ v₁ (fun t ht _ => h t ht) s₁) s₂) s₃) s₄) s₅ _ (by omega) (by omega)

end Lachesis.Samp
