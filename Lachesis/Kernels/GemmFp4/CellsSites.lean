import Kernels.GemmFp4.CellsCalls

/-! # Only the elected lane in the even CTA issues multiplies and copies the factors -/
namespace Lachesis.GemmFp4
open Front Static Warp
set_option maxRecDepth 30000
set_option maxHeartbeats 2200000
variable {ℓ : KLaunch} {t : Thread ℓ} {win : Bool} {p : Spot} {i k q j n : Nat} {x : Nat → Nat}

/-- The MMA warp's elected lane in the first CTA of a pair: the only thread that copies factors and multiplies. -/
structure Lead (t : Thread ℓ) (win : Bool) : Prop where
  warp : kind t = 4
  first : rank t = 0
  won : win = true

theorem feeds_iff (line : p.pc ∈ feeds) : Made t win p ↔ Lead t win ∧ p.i < turns ℓ (pair t) ∧ p.k < steps ℓ ∧ p = ⟨1,p.i,1,p.k,p.pc⟩ := by
  have table := Role.Ok.each (P := fun r => ∀ q ∈ feeds, r.inHead q = false ∧ r.inOpening q = false ∧
    r.inClosing q = false ∧ r.inTail q = false ∧ ∀ early, r.inStep early q ↔ r.w = 4 ∧ r.rank = 0 ∧ r.win = true)
    (by decide +kernel) (Contract.kind_role t win) _ line
  obtain ⟨no,before,after,last,at_⟩ := table
  rw [made_iff ((by decide : ∀ x ∈ feeds, x ∈ control) _ line)]
  simp only [no,before,after,last,at_,Bool.false_eq_true,and_false,or_false,false_or]
  constructor
  · rintro ⟨i,hi,k,hk,eq,w,r,won⟩
    simp only [Role.bodies,w,show ¬(4:Nat) < 4 by decide,ite_false] at hk
    refine ⟨⟨w,r,won⟩,?_,?_,?_⟩ <;> rw [eq] <;> first | exact hi | exact hk
  · rintro ⟨⟨w,r,won⟩,hi,hk,eq⟩
    refine ⟨_,hi,_,?_,eq,w,r,won⟩
    simp [role,Role.bodies,w,hk]

theorem fill_call (hq : fills[q]? = some n) : callAt t ⟨1,i,1,k,n⟩ x = factor (464 + 4 * q) (fillFrom ((i * steps ℓ + k) % 5) q) := by
  have : q < 12 := (List.getElem?_eq_some_iff.mp hq).1
  interval_cases q <;> cases hq <;> rfl

theorem sum_call (hj : sums[j]? = some n) : callAt t ⟨1,i,1,k,n⟩ x =
    multiply i ((i * steps ℓ + k) % 5) j (464 + 4 * j) (480 + 8 * j) (if j = 0 then min k 1 else 1) := by
  have : j < 4 := (List.getElem?_eq_some_iff.mp hj).1
  interval_cases j <;> cases hj <;> rfl


end Lachesis.GemmFp4
