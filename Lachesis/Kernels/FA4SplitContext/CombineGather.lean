import Proofs.Kit.Flow.Arith
import Proofs.Kit.Flow.Rules
import Kernels.FA4Causal.Reckon

/-! # What bounds the speculative fetches in combine

The first three vector copies test d itself. All later copies test R, the
signed maximum of the lane proposals. A lane beyond d has read the shared
constant minus infinity. Hence it cannot propose its index. Even for
exceptional input data the compare, select and butterfly give R < d.
The number of iterations is R+1 in 32 bits, zero for the all-empty case.
-/

namespace Lachesis.FA4SplitContext.Combine
open Flow
open Lachesis.Float (f32)
open FA4Causal (negInf)

/-- C216–217. A tail lane goes to C232, not to the global log copy. -/
theorem log_guard {s d : Nat} (hs : s < 32) (hd : d ≤ 9) :
    (AluOp.setp .ge 32 false).apply [s,d] = 0 ↔ s < d := by
  rw [a_geu, ind_eq]
  omega

/-- C200 and C275,284. Once a row is live the three initial copies are
guarded exactly by the split count. -/
theorem initial_guard {d : Nat} (hd : d ≤ 9) :
    ((AluOp.setp .lt 32 true).apply [d,1] = 0 ↔ 0 < d) ∧
    ((AluOp.setp .lt 32 false).apply [d,2] = 0 ↔ 1 < d) ∧
    ((AluOp.setp .lt 32 false).apply [d,3] = 0 ↔ 2 < d) := by
  rw [a_lts, a_ltu, a_ltu, ind_eq, ind_eq, ind_eq, toInt_small (by omega), toInt_small (by decide)]
  omega

/-- C316–317. Lanes that did not request a log get the neutral element. -/
theorem propose {v s d p r : Nat} (pad : d ≤ s → v = negInf)
    (cmp : (AluOp.fsetp ⟨true,false,true,true⟩ f32 false 1).gives [v,negInf] p)
    (sel : AluOp.selp.gives [s,0xffffffff,p] r) : r = 0xffffffff ∨ r = s ∧ s < d := by
  rw [gives_apply rfl, a_sel] at sel
  split at sel
  · exact .inl sel
  · next hp =>
      refine .inr ⟨sel, lt_of_not_ge fun h => hp ?_⟩
      rw [pad h, gives_apply rfl] at cmp
      exact cmp.trans (by rfl)

/-- C318–327. A stage keeps the greatest proposal among lanes congruent to
the target lane modulo the new stride, counted in signed order. -/
structure Maxima (proposals v : Nat → Nat) (stride : Nat) : Prop where
  selected : ∀ i < 32, ∃ j < 32, v i = proposals j
  greatest : ∀ i < 32, ∀ j < 32, j % stride = i % stride →
    toInt 32 (proposals j) ≤ toInt 32 (v i)

theorem Maxima.start (v : Nat → Nat) : Maxima v v 32 := by
  refine ⟨fun i hi => ⟨i,hi,rfl⟩, fun i hi j hj h => ?_⟩
  rw [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at h
  rw [h]

private theorem partner : ∀ i < 32, ∀ k ∈ [16,8,4,2,1],
    let t := (shflSrc .bfly i k 31).1 % 32
    t % (2*k) = if i % (2*k) < k then i % (2*k) + k else i % (2*k) - k := by
  decide +kernel

private theorem halves {i j k : Nat} (hi : i < 32) (hk : k ∈ [16,8,4,2,1])
    (eq : j % k = i % k) :
    j % (2*k) = i % (2*k) ∨
    j % (2*k) = ((shflSrc .bfly i k 31).1 % 32) % (2*k) := by
  have ht := partner i hi k hk
  dsimp only at ht
  rw [ht]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl <;> split <;> omega

private theorem signed_max {x y z : Nat} (hx : x < 2^32) (hy : y < 2^32)
    (g : (AluOp.max 32 true).gives [x,y] z) :
    (z = x ∨ z = y) ∧ toInt 32 x ≤ toInt 32 z ∧ toInt 32 y ≤ toInt 32 z := by
  rw [gives_apply rfl] at g
  simp only [AluOp.apply, Cmp.on, Cmp.test, ↓reduceIte, decide_eq_true_eq,
    Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at g
  split at g <;> subst z <;> omega

theorem Maxima.step {u v w : Nat → Nat} {k : Nat}
    (hu : ∀ i < 32, u i < 2^32)
    (prior : Maxima u v (2*k)) (hk : k ∈ [16,8,4,2,1])
    (g : ∀ i < 32, (AluOp.max 32 true).gives
      [v i, v ((shflSrc .bfly i k 31).1 % 32)] (w i)) :
    Maxima u w k := by
  have hv (i : Nat) (hi : i < 32) : v i < 2^32 := by
    obtain ⟨j,hj,eq⟩ := prior.selected i hi
    rw [eq]
    exact hu j hj
  have pair (i : Nat) (hi : i < 32) :=
    signed_max (hv i hi) (hv _ (Nat.mod_lt _ (by decide : 0 < 32))) (g i hi)
  constructor
  · intro i hi
    rcases (pair i hi).1 with h | h
    · rw [h]; exact prior.selected _ hi
    · rw [h]; exact prior.selected _ (Nat.mod_lt _ (by decide : 0 < 32))
  · intro i hi j hj h
    rcases halves hi hk h with h | h
    · exact (prior.greatest _ hi _ hj h).trans (pair i hi).2.1
    · exact (prior.greatest _ (Nat.mod_lt _ (by decide : 0 < 32)) _ hj h).trans (pair i hi).2.2

/-- All five butterfly steps over the actual lane sources. -/
theorem last_max {u v₁ v₂ v₃ v₄ v₅ : Nat → Nat}
    (hu : ∀ i < 32, u i = 0xffffffff ∨ u i = i)
    (s₁ : ∀ i < 32, (AluOp.max 32 true).gives [u i, u ((shflSrc .bfly i 16 31).1 % 32)] (v₁ i))
    (s₂ : ∀ i < 32, (AluOp.max 32 true).gives [v₁ i, v₁ ((shflSrc .bfly i 8 31).1 % 32)] (v₂ i))
    (s₃ : ∀ i < 32, (AluOp.max 32 true).gives [v₂ i, v₂ ((shflSrc .bfly i 4 31).1 % 32)] (v₃ i))
    (s₄ : ∀ i < 32, (AluOp.max 32 true).gives [v₃ i, v₃ ((shflSrc .bfly i 2 31).1 % 32)] (v₄ i))
    (s₅ : ∀ i < 32, (AluOp.max 32 true).gives [v₄ i, v₄ ((shflSrc .bfly i 1 31).1 % 32)] (v₅ i)) :
    Maxima u v₅ 1 := by
  have h (i : Nat) (hi : i < 32) : u i < 2^32 := by have := hu i hi; omega
  have h1 := Maxima.step (k := 16) h (Maxima.start u) (by decide) s₁
  have h2 := Maxima.step (k := 8) h h1 (by decide) s₂
  have h3 := Maxima.step (k := 4) h h2 (by decide) s₃
  have h4 := Maxima.step (k := 2) h h3 (by decide) s₄
  exact Maxima.step (k := 1) h h4 (by decide) s₅

/-- C356 writes lane zero's maximum, which C378 reads. The subsequent
addition and unsigned test distinguish the zero-trip case. A live proposal
forces that split to be included, even if its weight rounds to zero. -/
theorem iteration_count {u v : Nat → Nat} {d n p : Nat} (hd : d ≤ 9)
    (hu : ∀ i < 32, u i = 0xffffffff ∨ u i = i ∧ i < d) (maxima : Maxima u v 1)
    (inc : (AluOp.add 32).gives [v 0,1] n)
    (skip : (AluOp.setp .gt 32 false).gives [v 0,2147483646] p) :
    n ≤ d ∧ (p ≠ 0 ↔ n = 0) ∧ (0 < n → v 0 = n-1) ∧
      ∀ i < 32, u i = i → i < n := by
  obtain ⟨j,hj,eq⟩ := maxima.selected 0 (by decide)
  rw [gives_apply rfl, a_add] at inc
  rw [gives_apply rfl, a_gtu] at skip
  have h : v 0 = 0xffffffff ∨ v 0 < d := by have := hu j hj; omega
  rw [skip, ind_ne]
  refine ⟨by omega, by omega, by omega, ?_⟩
  intro i hi e
  have hi' := maxima.greatest 0 (by decide) i hi (by omega)
  rw [e, toInt_small (by omega)] at hi'
  rcases h with h | h
  · rw [h, show toInt 32 0xffffffff = -1 by rfl] at hi'
    omega
  · rw [toInt_small (by omega)] at hi'
    omega

/-- The *same* guard in C413,452,489,526 and 577. No property of the
positive-weight test that follows the wait is needed. -/
theorem prefetch_guard {n d k r : Nat} (count : n ≤ d) (hd : d ≤ 9)
    (visit : k < n) (last : r = n-1) :
    ((AluOp.setp .gt 32 true).apply [k+3,r] = 0 ↔ k+3 < n) ∧
    ((AluOp.setp .gt 32 true).apply [k+3,r] = 0 → k+3 < d) := by
  rw [a_gts, ind_eq, toInt_small (by omega), toInt_small (by omega)]
  omega

end Lachesis.FA4SplitContext.Combine
