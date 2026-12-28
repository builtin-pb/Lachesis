import Kernels.GemmFp4.Parity

/-! # The slots of one mbarrier phase

A phase of `FULL` begins with its arrivals, the loader's with the expected byte count first and in the first CTA the relay's next; the
five copies of the CTA's own loader follow, in instruction order. -/
namespace Lachesis.GemmFp4
open Front Static Warp
set_option maxRecDepth 30000
set_option maxHeartbeats 2800000

def Word.position : Word → Seat → Nat
  | .full u _, s => if s.2 = 232 then 0 else if s.2 = 616 then 1 else 2 - u % 2 + ships.idxOf s.2
  | .accEmpty _, s => 128*s.1+s.2
  | .paired _, s => s.2
  | _, _ => 0

variable {w : Word} {s s' : Seat} {j : Nat}

/-- What is due at a stage of `FULL` depends on its CTA's rank alone. -/
theorem Word.full_rank (u g : Nat) : ∃ r < 2, due (.full u g) = due (.full r 0) ∧ (Word.full u g).position = (Word.full r 0).position ∧
    (Word.full u g).mode = (Word.full r 0).mode :=
  ⟨u % 2,Nat.mod_lt _ (by decide),due_rank u g,by funext s; simp [position],by simp [mode,size]⟩

theorem Word.position_lt (hs : s ∈ due w) : w.position s < w.mode.slots := by
  cases w with
  | full u g =>
    obtain ⟨r,hr,d,p,m⟩ := full_rank u g
    rw [p,m]; rw [d] at hs
    exact (by decide : ∀ r < 2, ∀ s ∈ due (.full r 0), (Word.full r 0).position s < (Word.full r 0).mode.slots) r hr s hs
  | accEmpty | paired =>
    simp only [due,Finset.mem_product,Finset.mem_singleton,Finset.mem_range] at hs
    simp only [position,mode,size,Ring.Mode.slots,List.length_nil]
    omega
  | _ => exact Nat.zero_lt_one

theorem Word.position_inj (hs : s ∈ due w) (ht : s' ∈ due w) (e : w.position s = w.position s') : s = s' := by
  cases w with
  | full u g =>
    obtain ⟨r,hr,d,p,_⟩ := full_rank u g
    rw [p] at e; rw [d] at hs ht
    exact (by decide : ∀ r < 2, ∀ s ∈ due (.full r 0), ∀ q ∈ due (.full r 0),
      (Word.full r 0).position s = (Word.full r 0).position q → s = q) r hr s hs s' ht e
  | _ =>
    simp only [due,Finset.mem_product,Finset.mem_singleton,Finset.mem_range] at hs ht
    simp [position] at e
    first | exact hs.trans ht.symm | exact Prod.ext (by omega) (by omega)

theorem Word.position_onto (lt : j < w.mode.slots) : ∃ s ∈ due w, w.position s = j := by
  cases w with
  | full u g =>
    obtain ⟨r,hr,d,p,m⟩ := full_rank u g
    rw [m] at lt; rw [d,p]
    exact (by decide : ∀ r < 2, ∀ j < (Word.full r 0).mode.slots, ∃ s ∈ due (.full r 0), (Word.full r 0).position s = j) r hr j lt
  | accEmpty =>
    change j < 256 at lt
    exact ⟨(j/128,j%128),by simp [due]; omega,by simp [position,Nat.div_add_mod]⟩
  | paired => exact ⟨(0,j),by simp only [due,Finset.mem_product,Finset.mem_range,Finset.mem_singleton]; exact ⟨trivial,lt⟩,rfl⟩
  | empty => exact ⟨(0,602),by simp [due],(Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ lt)).symm⟩
  | accFull => exact ⟨(0,631),by simp [due],(Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ lt)).symm⟩

end Lachesis.GemmFp4
#print axioms Lachesis.GemmFp4.Word.position_onto
