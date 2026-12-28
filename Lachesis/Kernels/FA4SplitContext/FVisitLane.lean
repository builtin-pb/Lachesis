import Kernels.FA4SplitContext.FVisitTrace
import Kernels.FA4SplitContext.FMailSetup
import Kernels.FA4SplitContext.W15Rounds
import Kernels.FA4SplitContext.MapProtectDomains

/-! # From the actual mailbox to bounds on later global writes -/
namespace Lachesis.FA4SplitContext
open Front Flow
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {H : History c S p f a}

namespace Tile.Visit
open W15
theorem lane (F : Frame H) (ht : t.1.val = 1) (warp : t.2.2.val/32 ≠ 15) :
    Lane H t := by
  constructor
  · rintro i b e ⟨v,ev⟩
    obtain ⟨r,hr,mem⟩ := Check.occurs ev
    obtain ⟨s,C⟩ := at_record F ht warp ev hr (Check.observed (Check.here (by decide))
      (.inr (.inl (Check.here (by decide)))) mem)
    have site := at_wait hr C.check C.other (b:=b) (e:=e) ⟨v,ev⟩
    have phases : first.all (fun i => Nat.beq (phase i) 0) = true := by decide
    have pos := C.pos.past
    rw [Nat.eq_of_beq_eq_true (List.all_eq_true.mp phases _ (by simpa using site))] at pos
    obtain ⟨a,w,rfl⟩ := C.wait site
    refine ⟨pos,?_,_,_,hr⟩
    simp at mem
    exact mem.1
  · rintro i e ⟨v,ev⟩
    obtain ⟨r,hr,mem⟩ := Check.occurs ev
    obtain ⟨s,C⟩ := at_record F ht warp ev hr (Check.observed (Check.here (by decide))
      (.inr (.inr (Check.here (by decide)))) mem)
    have site := at_give hr C.check C.other (e:=e) ⟨v,ev⟩
    have phases : last.all (fun i => Nat.beq (phase i) 2) = true := by decide
    have pos := C.pos.past
    rw [Nat.eq_of_beq_eq_true (List.all_eq_true.mp phases _ (by simpa using site))] at pos
    obtain ⟨w,rfl⟩ := C.give site
    exact ⟨pos,_,hr⟩

end Tile.Visit

namespace W15

theorem inputs (F : Frame H) (E : Election H) :
    Setup H ∧ Domains H ∧ (∀ t : S.Thread, t.1.val = 1 → Corr.Receipt H t) := by
  have A := classified F E
  have G := pick_setup A (Tile.bare_setup F)
  have M := pick_mail A (Tile.bare_mail F)
  have C := consumers A (fun _ ht w => ⟨_,(Tile.Visit.lane F ht w).consumer⟩)
  have R : ∀ t : S.Thread, t.1.val = 1 → Corr.Receipt H t :=
    fun _ ht => guarded G M C (producers A) ht
  exact ⟨G,domains F R M,R⟩

end W15
end Lachesis.FA4SplitContext

#print axioms Lachesis.FA4SplitContext.W15.inputs
