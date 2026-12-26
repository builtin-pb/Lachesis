import Kernels.TopkMask.RadixIssued
import Kernels.TopkMask.RadixSync

/-! # Simultaneous accesses within a barrier interval

Overlapping ordinary words have one writer instruction. Only the
unit additions may be concurrent. The election interval needs a
bound from the three local histograms but no hypothesis about ties. -/

namespace Lachesis.TopkMask.Radix.Crew
open Front Exec
set_option Elab.async false

variable {S : Launches} {H : History S} {T : ∀ t, H.Trace t}
  {κ : Fin S.launches.length} {c i d b j u pc q o : Nat} {A : Crew T κ c i}
  {E F : H.E} {op op' : Op Empty .thread}

theorem no_conflict (clean : ¬H.X.Failed) (between : A.Between)
    (hj : j < 1024) (hu : u < 1024)
    (left : (A.body j).At d b pc E (.acc ⟨Lane.sharedWord (A.thread j) o,op⟩))
    (right : (A.body u).At d b q F (.acc ⟨Lane.sharedWord (A.thread u) o,op'⟩))
    (ready : b = 23 → A.Ready d 22)
    (bounds : b = 23 → A.Ready d 22 → ∀ j < 256, A.sums d 0 j ≤ maxGlobal)
    (ne : E ≠ F) (write : H.X.Writes E) :
    H.X.AtomicWith E F ∨ H.X.Cause E F ∨ H.X.Cause F E := by
  have w : op.writes := by
    rw [Writes,acc?,left.event] at write
    cases op <;> exact write
  have hk := (A.launch j hj).trans (A.launch u hu).symm
  have hc := (A.cta j hj).trans (A.cta u hu).symm
  have eq := word_eq hk hc o
  have mem : (some (A.thread j).1.val,Loc.byte smem (some ((A.thread j).2.1.val,none)) o)
      ∈ Lane.sharedWord (A.thread j) o := List.mem_cons_self
  rcases (Access.shared_cases left.access right.access w mem (eq ▸ mem)).2 with
    ⟨same,rfl,skip⟩|⟨_,x,y,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · rw [A.lane j hj,A.lane u hu] at same
    subst u
    exact (ne (left.same_write right w skip)).elim
  · have he := left.event
    have hf := right.event
    exact .inl (H.gpu_strong he hf hk
      (by rw [scope?,acc?,he]; rfl) (by rw [scope?,acc?,hf]; rfl) (fun _ _ => eq)).atomic
  · have same := one_writer clean between (ready rfl) (bounds rfl (ready rfl)) hj hu left right
    subst u
    exact (ne (left.same_write right w (by decide))).elim

end Lachesis.TopkMask.Radix.Crew
#print axioms Lachesis.TopkMask.Radix.Crew.no_conflict
