import Kernels.GemmFp4.Parity

/-! # The slots of one mbarrier phase

For FULL, the expected byte count has the first slot. The two blocks
then contribute five copy completions apiece in instruction order. -/
namespace Lachesis.GemmFp4
open Front Static Warp
set_option maxRecDepth 30000
set_option maxHeartbeats 2800000

def Word.position : Word → Seat → Nat
  | .full .., s => if s.2 = 244 then 0 else 1 + 5*s.1 + ships.idxOf s.2
  | .accEmpty _, s => 128*s.1+s.2
  | .paired _, s => s.2
  | _, _ => 0

variable {w : Word} {s s' : Seat} {j : Nat}

theorem Word.position_lt (hs : s ∈ due w) : w.position s < w.mode.slots := by
  cases w with
  | full => exact (by decide : ∀ s ∈ due (.full 0 0), (Word.full 0 0).position s < (Word.full 0 0).mode.slots) s hs
  | accEmpty | paired =>
    simp only [due,Finset.mem_product,Finset.mem_singleton,Finset.mem_range] at hs
    simp only [position,mode,size,Ring.Mode.slots,List.length_nil]
    omega
  | _ => exact Nat.zero_lt_one

theorem Word.position_inj (hs : s ∈ due w) (ht : s' ∈ due w) (e : w.position s = w.position s') : s = s' := by
  cases w with
  | full =>
    exact (by decide : ∀ s ∈ due (.full 0 0), ∀ r ∈ due (.full 0 0),
      (Word.full 0 0).position s = (Word.full 0 0).position r → s = r) s hs s' ht e
  | _ =>
    simp only [due,Finset.mem_product,Finset.mem_singleton,Finset.mem_range] at hs ht
    simp [position] at e
    first | exact hs.trans ht.symm | exact Prod.ext (by omega) (by omega)

theorem Word.position_onto (lt : j < w.mode.slots) : ∃ s ∈ due w, w.position s = j := by
  cases w with
  | full =>
    exact (by decide : ∀ j < (Word.full 0 0).mode.slots, ∃ s ∈ due (.full 0 0), (Word.full 0 0).position s = j) j lt
  | accEmpty =>
    change j < 256 at lt
    exact ⟨(j/128,j%128),by simp [due]; omega,by simp [position,Nat.div_add_mod]⟩
  | paired => exact ⟨(0,j),by simp only [due,Finset.mem_product,Finset.mem_range,Finset.mem_singleton]; exact ⟨trivial,lt⟩,rfl⟩
  | empty => exact ⟨(0,611),by simp [due],(Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ lt)).symm⟩
  | accFull => exact ⟨(0,628),by simp [due],(Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ lt)).symm⟩

end Lachesis.GemmFp4
#print axioms Lachesis.GemmFp4.Word.position_onto
