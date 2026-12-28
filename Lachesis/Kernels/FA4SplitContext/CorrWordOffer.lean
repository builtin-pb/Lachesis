import Kernels.FA4SplitContext.CorrWord
import Kernels.FA4SplitContext.SoftMarkers
import Kernels.FA4SplitContext.SoftRegion

/-! # The corresponding write between two softmax markers -/
namespace Lachesis.FA4SplitContext.Corr.Fix
open Front Flow Prepare Tile
open Dispatch (Location Record)
open Soft (Transcript)
variable {S : Launches} {t s : S.Thread} {c : FA4SplitContext.Call}
  {p f a : Launched} {H : History c S p f a} {B : Block c}
  {D : Transcript} {i j k u d q v : Nat}

namespace Block

theorem turns_size (B : Block c) : turns c B.b B.s = Soft.size B - 1 := rfl

noncomputable def offerWordAt (p f : Launched) (t : S.Thread) (B : Block c) (j d : Nat) :=
  Soft.atBlock p f t B j + if j=Soft.size B then d else 4

def wordClaim (B : Block c) (D : Transcript) (j d v : Nat) : Prop :=
  if d=0 then v = (if j=Soft.size B then D.total else D.scale j)
  else Soft.reported B D v

theorem word_le (pos : 0<Soft.size B) (w : B.Word j d) : j ≤ Soft.size B ∧ d ≤ 1 := by
  obtain ⟨_,lt,hd⟩ := w
  rw [turns_size] at lt
  omega

theorem offer_lt_gate (w : B.Word j d) :
    offerWordAt p f t B j d < Soft.gateAt p f t B j := by
  obtain ⟨_,_,hd⟩ := w
  rw [offerWordAt,Soft.gateAt]
  split <;> omega

theorem wake_lt_offer (pos : 0<Soft.size B) (w : B.Word j d) :
    Soft.wakeAt p f t B j < offerWordAt p f t B j d := by
  have le := (word_le pos w).1
  obtain ⟨nz,_,_⟩ := w
  cases j with
  | zero => omega
  | succ j =>
    rw [Soft.wakeAt,if_neg (show j≠Soft.size B by omega),offerWordAt]
    have h := Soft.width_le (f:=f) (t:=t)
    exact lt_of_lt_of_le (Soft.earlier_block (by omega : j<j+1) (by omega : Soft.width f t-1<Soft.width f t))
      (Nat.le_add_right _ _)

theorem offer_sorted (pos : 0<Soft.size B) (w : B.Word j d) (z : B.Word k d)
    (lt : j<k) : offerWordAt p f t B j d < offerWordAt p f t B k d := by
  have short := (word_le pos w).2
  have width := Soft.width_le (f:=f) (t:=t)
  rw [offerWordAt,offerWordAt]
  exact lt_of_lt_of_le (Soft.earlier_block lt (by split <;> omega)) (Nat.le_add_right _ _)

theorem offer_get (pos : 0<Soft.size B) (w : B.Word j d) :
    ∃ pc allow expected,
      (Soft.trace p f t B D)[offerWordAt p f t B j d]? =
        some (Soft.scalar pc (Soft.laneWord t (316+1024*d)) allow expected) ∧
      ∀ v, allow v → (∀ z, expected=some z → v=z) → B.wordClaim D j d v := by
  have le := (word_le pos w).1
  obtain ⟨nz,_,hd⟩ := w
  rw [offerWordAt]
  by_cases last : j=Soft.size B
  · subst j
    rw [if_pos rfl]
    rcases hd with rfl|⟨_,rfl⟩
    · refine ⟨_,_,_,Soft.denominator pos,?_⟩
      intro v _ val
      rw [wordClaim,if_pos rfl,if_pos rfl]
      exact val _ rfl
    exact ⟨_,_,_,Soft.reference pos,fun _ h _ => h⟩
  have eq : d=0 := by rw [turns_size] at hd; omega
  rw [if_neg last,eq]
  cases j with
  | zero => omega
  | succ j =>
    refine ⟨_,_,_,Soft.corrected (by omega : j+1<Soft.size B),?_⟩
    intro v _ val
    rw [wordClaim,if_pos rfl,if_neg last]
    exact val _ rfl

end Block
end Lachesis.FA4SplitContext.Corr.Fix

#print axioms Lachesis.FA4SplitContext.Corr.Fix.Block.offer_get
