import Kernels.DeepSeekRouter.Buffer
import Proofs.Kit.Value.Observe

/-! # Fresh and final global words

A byte can have two launch-local names, but exactly one array and
offset. Final uses the actual memory numbers at the end of coherence. -/

namespace Lachesis.Router
open Front Exec

def spanBytes (k : KLaunch) (x : Arr) (o n : Nat) : List (Option Nat × Loc) :=
  (List.range n).map fun j => (none,arrayLoc k x (o+j))

theorem mem_span {k : KLaunch} {x : Arr} {o n : Nat} {l : Option Nat × Loc} :
    l ∈ spanBytes k x o n ↔ ∃ j < n, (none,arrayLoc k x (o+j)) = l := by
  simp [spanBytes]

namespace History
variable {g : Gate} {S : Launches} {a b : Launched} (H : History g S a b)
    {x y : Arr} {o p n m : Nat}

include H

theorem byte_inj (ho : o < x.bytes g a.ℓ) (hp : p < y.bytes g a.ℓ)
    (eq : arrayLoc a.ℓ x o = arrayLoc a.ℓ y p) : x = y ∧ o = p := by
  have hx := H.array_loc x o ho
  have h := allocLoc_inj (hx.trans (congrArg some eq)) (H.array_loc y p hp)
  by_cases same : x = y
  · subst y; exact ⟨rfl,Nat.add_left_cancel h⟩
  have := H.contract.separate x y same
  unfold Apart at this
  omega

theorem overlap (ho : o+n ≤ x.bytes g a.ℓ) (hp : p+m ≤ y.bytes g a.ℓ)
    {l} (hl : l ∈ spanBytes a.ℓ x o n) (hr : l ∈ spanBytes a.ℓ y p m) :
    x = y ∧ o < p+m ∧ p < o+n := by
  obtain ⟨i,hi,rfl⟩ := mem_span.mp hl
  obtain ⟨j,hj,h⟩ := mem_span.mp hr
  obtain ⟨eq,s⟩ := H.byte_inj (x := y) (y := x) (o := p+j) (p := o+i)
    (by omega) (by omega) (Prod.mk.inj h).2
  exact ⟨eq.symm,by omega,by omega⟩

theorem same_cell {i j : Nat} (hi : i < x.length a.ℓ) (hj : j < y.length a.ℓ)
    {l} (hl : l ∈ spanBytes a.ℓ x (x.width g * i) (x.width g))
    (hr : l ∈ spanBytes a.ℓ y (y.width g * j) (y.width g)) : x = y ∧ i = j := by
  have left {x : Arr} {i : Nat} (hi : i < x.length a.ℓ) :
      x.width g * i + x.width g ≤ x.bytes g a.ℓ := by
    rw [← Nat.mul_succ]
    exact Nat.mul_le_mul_left _ hi
  obtain ⟨rfl,h₁,h₂⟩ := H.overlap (left hi) (left hj) hl hr
  rw [← Nat.mul_succ] at h₁ h₂
  exact ⟨rfl, le_antisymm
    (Nat.le_of_not_gt fun h => h₁.not_ge (Nat.mul_le_mul_left _ h))
    (Nat.le_of_not_gt fun h => h₂.not_ge (Nat.mul_le_mul_left _ h))⟩

theorem array_fp {t : S.Thread} {e : H.E} {q k op}
    (hi : o+n ≤ x.bytes g a.ℓ)
    (he : H.X.ev e = .own t q k (.acc ⟨arrayBytes (S := S) a.ℓ t x o n, op⟩)) :
    H.X.fp e = spanBytes a.ℓ x o n := by
  rw [fp_own he]
  simp only [Ev.fp,arrayBytes,spanBytes,List.map_map]
  apply List.map_congr_left
  intro j hj
  have h := List.mem_range.mp hj
  obtain ⟨i,_,_,_,_,eq⟩ := allocLoc_byte (H.array_loc x (o+j) (by omega))
  dsimp only [Function.comp_apply]
  rw [eq,Launches.byte_heap (List.getElem?_eq_getElem t.1.isLt)]
  have eqm : (S.launches[t.1.val]'t.1.isLt).memory = id := H.same_mem t.1
  rw [eqm]; rfl

theorem global_space (l : Loc) : H.X.space (none,l) = .global := by
  rw [H.graph.space]
  rfl

theorem global_bits {l} (hl : l ∈ spanBytes a.ℓ x o n) : (H.X.space l).bits = 8 := by
  obtain ⟨_,_,rfl⟩ := mem_span.mp hl
  rw [H.global_space]; rfl

theorem span_at (hi : o+n ≤ x.bytes g a.ℓ) :
    ∃ ls, bytesAt a.ℓ (x.addr a.ℓ + o) n = some ls ∧ ls.map (none, ·) = spanBytes a.ℓ x o n := by
  refine ⟨(List.range n).map (fun i => arrayLoc a.ℓ x (o+i)),?_,by simp [spanBytes]⟩
  apply mapM_some
  intro j hj
  rw [Nat.add_assoc]
  exact H.array_loc _ _ (by have := List.mem_range.mp hj; omega)

theorem nodup (hi : o+n ≤ x.bytes g a.ℓ) : (spanBytes a.ℓ x o n).Nodup := by
  obtain ⟨_,hb,eq⟩ := H.span_at hi
  rw [← eq]
  exact (bytesAt.distinct hb).map fun _ _ h => (Prod.mk.inj h).2

end History
end Lachesis.Router
#print axioms Lachesis.Router.History.array_fp
