import Kernels.SparseAttention.GeometryQLoad
import Kernels.SparseAttention.GeometryGather
import Kernels.SparseAttention.GeometryRotary

/-! # All initial reads for Q, K and V are inside their host buffers -/

namespace Lachesis.SparseAttention.Mma
open Front Box

variable {k : KLaunch} {E : Type} {X : Exec (ids (Thread k) Nat Nat Loc) E}
    {r t u g i l s : Nat} {rot : Bool}

def ReadOnly (X : Exec (ids (Thread k) Nat Nat Loc) E) :=
  ∀ a : Arr, a = .q ∨ a = .kv → ∀ x, a.addr k ≤ x ∧ x < a.addr k+a.size k →
    ∀ w, X.Writes w → X.In w (hostAt k x) → X.IsInit w

theorem ReadOnly.query (h : ReadOnly X) (hr : r < rows k) (hi : i < (Head.q rot).strips) :
    Original X ((Head.q rot).host k r i) := by
  intro a ha
  obtain ⟨⟨j,e,y⟩,hq,rfl⟩ := List.mem_map.mp ha
  obtain ⟨hj,he,hy⟩ := mem_indices.mp hq
  apply h .q (.inl rfl)
  cases rot <;> simp only [Head.atGlobal,Head.arr,Head.stride,Head.col,Head.width,
    Head.strips,Arr.size] at hi he hj hy ⊢ <;> omega

theorem ReadOnly.gather (h : ReadOnly X) (hi : i < 8) :
    Original X (fromPool k r t u g i) := by
  intro a ha
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp ha
  obtain ⟨hit,hv⟩ := List.mem_filter.mp hq
  obtain ⟨_,he,hy⟩ := mem_indices.mp hit
  have valid := of_decide_eq_true hv
  apply h .kv (.inr rfl)
  simp only [fetched,Arr.size]
  omega

theorem ReadOnly.rotary (h : ReadOnly X) (hs : s < pool k) :
    Original X (Rotary.input k s l) := by
  intro a ha
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp ha
  rw [List.mem_range] at hz
  apply h .kv (.inr rfl)
  simp only [Rotary.source,Arr.size]
  omega

end Lachesis.SparseAttention.Mma
