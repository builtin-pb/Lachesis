import Kernels.FA4SplitContext.CombineLayout
import Kernels.FA4SplitContext.Partition

/-! # A byte of a used partial belongs to no unused slot

This part of Accesses.unused works on every prefix. The packed query
index determines the request, whose own published d is the cutoff. No
uniform count, ordering of the blocks, or prior contents are required.
-/

namespace Lachesis.FA4SplitContext
open Front

theorem AtByte.address {k : KLaunch} {x y : Nat} {l : Option Nat × Loc}
    (hx : AtByte k x l) (hy : AtByte k y l) : x = y := by
  obtain ⟨u,hu,rfl⟩ := hx
  obtain ⟨v,hv,e⟩ := hy
  cases e
  exact KLaunch.allocLoc_inj hu hv

namespace Host
variable {c : Call} {p f a : Launched} (H : Host c p f a)
  {b b' i i' h h' s s' j j' : Nat} {l : Option Nat × Loc} {count : Nat → Nat}
include H

theorem query_lt (hb : b < c.batch) (hi : i < c.nq b) :
    c.q b+i < c.queries := by
  have end_ : c.q (b+1) ≤ c.queries := (H.prefix_mono hb le_rfl).1
  unfold Call.nq at hi
  omega

theorem query_inj (hb : b < c.batch) (hi : i < c.nq b)
    (hb' : b' < c.batch) (hi' : i' < c.nq b') (eq : c.q b+i = c.q b'+i') :
    b = b' ∧ i = i' := by
  unfold Call.nq at hi hi'
  rcases lt_trichotomy b b' with h | h | h
  · have := (H.prefix_mono (show b+1 ≤ b' from h) hb'.le).1
    omega
  · subst b'
    exact ⟨rfl,Nat.add_left_cancel eq⟩
  · have := (H.prefix_mono (show b'+1 ≤ b from h) hb.le).1
    omega

theorem part_unused
    (hb : b < c.batch) (hi : i < c.nq b) (hh : h < 16) (hj : j < 512)
    (live : s < count b)
    (hit : AtByte f.ℓ (c.base .part + 4*c.vector (c.q b+i) h 0 s + j) l)
    (hb' : b' < c.batch) (hi' : i' < c.nq b') (hh' : h' < 16) (hj' : j' < 512)
    (unused : count b' ≤ s') :
    ¬AtByte f.ℓ (c.base .part + 4*c.vector (c.q b'+i') h' 0 s' + j') l := by
  intro other
  have addr := hit.address other
  have same : c.vector (c.q b+i) h 0 s = c.vector (c.q b'+i') h' 0 s' := by
    unfold Call.vector at addr ⊢
    omega
  obtain ⟨row,_,_,eq⟩ := Call.vector_inj (H.query_lt hb hi) hh (by decide)
    (H.query_lt hb' hi') hh' (by decide) same
  obtain ⟨rfl,_⟩ := H.query_inj hb hi hb' hi' row
  omega

theorem log_unused
    (hb : b < c.batch) (hi : i < c.nq b) (hh : h < 16) (hj : j < 4)
    (live : s < count b)
    (hit : AtByte f.ℓ (c.base .logs + 4*c.logIndex (c.q b+i) h s + j) l)
    (hb' : b' < c.batch) (hi' : i' < c.nq b') (hh' : h' < 16) (hj' : j' < 4)
    (unused : count b' ≤ s') :
    ¬AtByte f.ℓ (c.base .logs + 4*c.logIndex (c.q b'+i') h' s' + j') l := by
  intro other
  have addr := hit.address other
  have same : c.logIndex (c.q b+i) h s = c.logIndex (c.q b'+i') h' s' := by omega
  obtain ⟨row,_,eq⟩ := Call.logIndex_inj (H.query_lt hb hi) hh
    (H.query_lt hb' hi') hh' same
  obtain ⟨rfl,_⟩ := H.query_inj hb hi hb' hi' row
  omega

end Host
end Lachesis.FA4SplitContext
