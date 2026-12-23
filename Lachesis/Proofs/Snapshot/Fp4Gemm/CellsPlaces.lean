import Proofs.Snapshot.Fp4Gemm.Accesses
import Proofs.Snapshot.Fp4Gemm.Ready.Matrix
import Proofs.Snapshot.Fp8Gemm.Grant.Only

/-! # Where a thread reaches Tensor Memory, and where it orders what it did there

From the table of places: the copies of factors and the multiplies are one lane's (`Lead`, `made_work`), the loads the epilogue's
(`made_strip`), and the fences and waits that order them are there in every turn (`made_mma`, `made_epilogue`, `made_leave`). -/
namespace Lachesis.Fp4
open Front Static Project Warp
open Flow (Term Valuation State)

variable {ℓ : KLaunch} {t : Thread ℓ} {win : Bool} {p : Spot} {i k q j n : Nat} {x : Nat → Nat}

/-- The MMA warp's elected lane in the first CTA of a pair: the only thread that copies factors and multiplies. -/
structure Lead (t : Thread ℓ) (win : Bool) : Prop where
  warp : kind t = 4
  first : rank t = 0
  won : win = true

theorem made_work (line : p.pc ∈ fills ++ sums) (made : Made t win p) : Lead t win ∧ p.i < turns ℓ (pair t) ∧ p.k < steps ℓ ∧ p = ⟨1,p.i,1,p.k,p.pc⟩ := by
  obtain ⟨i,hi,k,hk,e,m⟩ := (made_step ((by decide : ∀ q ∈ fills ++ sums, q ∈ stepLines) _ line)).mp made
  obtain ⟨w,r,won⟩ := Role.Ok.each (P := fun r => ∀ b, ∀ q ∈ fills ++ sums, r.inStep b q → r.w = 4 ∧ r.rank = 0 ∧ r.win = true) (by decide +kernel)
    (Host.kind_role t win) _ _ line m
  rw [bodies_steps (show 4 ≤ kind t from w.ge)] at hk
  rw [e]; exact ⟨⟨w,r,won⟩,hi,hk,rfl⟩

theorem made_strip (line : p.pc = 734) (made : Made t win p) : kind t < 4 ∧ p.i < turns ℓ (pair t) ∧ p.k < 8 ∧ p = ⟨1,p.i,1,p.k,734⟩ := by
  obtain ⟨i,hi,k,hk,e,m⟩ := (made_step (by rw [line]; decide)).mp made
  rw [line] at m e
  have low : kind t < 4 := Role.Ok.each (P := fun r => ∀ b, r.inStep b 734 → r.w < 4) (by decide +kernel) (Host.kind_role t win) _ m
  rw [show (role t win).bodies ℓ = 8 from ite_eq_left low] at hk
  rw [e]; exact ⟨low,hi,hk,rfl⟩

/-- What an epilogue lane calls in every turn, and in its tail. -/
theorem made_epilogue (low : kind t < 4) (hi : i < turns ℓ (pair t)) : Made t win ⟨1,i,0,0,724⟩ ∧ Made t win ⟨1,i,0,0,725⟩ ∧ Made t win ⟨1,i,1,1,753⟩ ∧
    Made t win ⟨1,i,1,1,754⟩ ∧ Made t win ⟨1,i,1,1,757⟩ := by
  have w : kind t ≠ 4 ∧ kind t ≠ 5 := by omega
  have turn {q : Nat} (line : q = 724 ∨ q = 725) : Made t win ⟨1,i,0,0,q⟩ :=
    (calls_opening (by rcases line with rfl | rfl <;> decide)).mpr ⟨hi,by simpa [Role.inOpening,role,w] using line⟩
  have strip {q : Nat} (line : q ∈ [753,754,757]) : Made t win ⟨1,i,1,1,q⟩ :=
    (calls_strip low ((by decide : ∀ q ∈ [753,754,757], q ∈ control) _ line)).mpr ⟨hi,by decide,by simp [Role.inStep,role,w]; exact .inr (by simpa using line)⟩
  exact ⟨turn (.inl rfl),turn (.inr rfl),strip (by decide),strip (by decide),strip (by decide)⟩

theorem made_leave (low : kind t < 4) : Made t win (farewell t 869) ∧ Made t win (farewell t 870) := by
  have w : kind t ≠ 4 ∧ kind t ≠ 5 := by omega
  exact ⟨(made_iff (by decide : 869 ∈ control)).mpr (.inr (.inr ⟨rfl,by simp [Role.inTail,role,w,farewell]⟩)),
    (made_iff (by decide : 870 ∈ control)).mpr (.inr (.inr ⟨rfl,by simp [Role.inTail,role,w,farewell]⟩))⟩

/-- What the leading MMA warp calls in every turn; its elected lane also copies and multiplies. -/
theorem made_mma (warp : kind t = 4) (first : rank t = 0) (hi : i < turns ℓ (pair t)) : Made t win ⟨1,i,0,0,455⟩ ∧
    ∀ k < steps ℓ, Made t win ⟨1,i,1,k,467⟩ ∧ (win = true → ∀ n ∈ fills ++ sums, Made t win ⟨1,i,1,k,n⟩) := by
  refine ⟨(calls_opening (by decide)).mpr ⟨hi,by simp [Role.inOpening,role,warp,first]⟩,fun k hk => ?_⟩
  have step {q : Nat} (line : q ∈ stepLines) (yes : (role t win).inStep (k = 1) q) : Made t win ⟨1,i,1,k,q⟩ :=
    (made_step (p := ⟨1,i,1,k,q⟩) line).mpr ⟨i,hi,k,by rw [bodies_steps warp.ge]; exact hk,rfl,yes⟩
  refine ⟨step (by decide) (by simp [Role.inStep,role,warp,first]),fun won n hn => step ((by decide : ∀ q ∈ fills ++ sums, q ∈ stepLines) _ hn) ?_⟩
  simp [Role.inStep,role,warp,first,won,show n ∈ feeds from hn]

/-! ## Their calls -/

/-- The shared row of the `q`-th copy at stage `s`. -/
def fillFrom (s q : Nat) : Nat := if q < 4 then 77952 + 128 * s + 32 * q else 78592 + 256 * s + 32 * (if q % 2 = 0 then (q-4) / 2 else (q-5) / 2 + 4)

theorem fill_call (hq : fills[q]? = some n) : callAt t ⟨1,i,1,k,n⟩ x = factor (464 + 4 * q) (fillFrom ((i * steps ℓ + k) % 5) q) := by
  have : q < 12 := (List.getElem?_eq_some_iff.mp hq).1
  interval_cases q <;> cases hq <;> rfl

theorem sum_call (hj : sums[j]? = some n) : callAt t ⟨1,i,1,k,n⟩ x =
    multiply i ((i * steps ℓ + k) % 5) j (464 + 4 * j) (480 + 8 * j) (if j = 0 then min k 1 else 1) := by
  have : j < 4 := (List.getElem?_eq_some_iff.mp hj).1
  interval_cases j <;> cases hj <;> rfl

/-- Any other call that is not an allocator's reaches no cell, no allocator and no pair's byte. -/
theorem call_away {rank tid c i k p : Nat} {x : Nat → Nat} : (Tensor.away (call ℓ rank tid c i k x p) || (call ℓ rank tid c i k x p matches .createPolicy ..) ||
    [734,643,872,881].contains p || (fills ++ sums).contains p) = true := by
  unfold call
  split_ifs
  · unfold prologue; split <;> rfl
  · unfold loader; split <;> rfl
  · unfold multiplier; split <;> rfl
  · unfold epilogue; split <;> rfl

end Lachesis.Fp4
