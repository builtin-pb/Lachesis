import Kernels.FA4SplitContext.SoftFeedTrack
import Kernels.FA4SplitContext.MatrixWalk

/-! # Matrix operations outside the score and probability words -/
namespace Lachesis.FA4SplitContext.Soft.Feed
open Front Flow Prepare Tile Tile.Matrix
open Dispatch (Location Record)

variable {pc x u n l v j a o : Nat} {w : Port} {d : Count} {winner : Fin 32}
  {fp fp' : List Location} {e : Env Reg Location} {b : Entry Location}
  {ys : List (Entry Location)}

def Uncounted (x u : Nat) (w : Port) (b : Entry Location) :=
  ∀ ⦃m r⦄, b.shape m r → Link.mark 1 (w.fp x u) r=false ∧
    ∀ fp, commits fp r=false

namespace Uncounted
theorem step (h : Uncounted x u w b) : Step x u l w d d b := by
  intro m r sh
  obtain ⟨lo,hi⟩ := h sh
  exact ⟨⟨by simp [lo],by simp [hi],by simp [hi]⟩,by simp [increment,lo,hi]⟩

theorem track (h : ∀ b ∈ ys, Uncounted x u w b) : Track x u l w d ys d := by
  induction ys with
  | nil => exact .nil
  | cons y ys ih =>
    exact .cons (h y (by simp)).step (ih (fun z hz => h z (by simp [hz])))

theorem load : Uncounted x u w (read pc fp v) := by
  rintro _ _ ⟨_,rfl⟩; exact ⟨rfl,fun _ => rfl⟩

theorem twin : Uncounted x u w (twins pc fp fp' v j) := by
  rintro _ _ ⟨_,_,rfl⟩; exact ⟨rfl,fun _ => rfl⟩

theorem arrive : Uncounted x u w (Tile.release pc fp n) := by
  rintro _ _ ⟨_,rfl⟩; exact ⟨rfl,fun _ => rfl⟩

theorem start : Uncounted x u w Tile.start := by
  rintro _ _ rfl; exact ⟨rfl,fun _ => rfl⟩

theorem leave : Uncounted x u w Tile.leave := by
  rintro _ _ rfl; exact ⟨rfl,fun _ => rfl⟩

theorem fence {f} : Uncounted x u w (fenceAt pc f) := by
  rintro _ _ rfl; exact ⟨rfl,fun _ => rfl⟩

theorem wait {odd} (ne : o ≠ w.base+8*u) :
    Uncounted x u w (Tile.observe pc (shared x o 8) odd) := by
  rintro _ _ ⟨_,_,rfl⟩
  refine ⟨?_,fun _ => rfl⟩
  have neq : shared x o 8 ≠ w.fp x u := fun h => ne (Corr.Fix.shared_offset h)
  simp [Link.mark,neq]

theorem meeting {g} : Uncounted x u w (exchange e pc g) := by
  rintro _ _ ⟨_,_,_,_,rfl|⟨rfl,_⟩|⟨rfl,_⟩⟩ <;>
    simp [Link.mark,commits,Port.fp,syncEvs,StepOut.fail,meetEv]

theorem adjust {s} : Uncounted x u w (Tile.adjust e pc s) := by
  rintro _ _ ⟨_,_,_,_,rfl|⟨rfl,_⟩⟩ <;>
    simp [Link.mark,commits,Port.fp,syncEvs,StepOut.fail,meetEv]

theorem bar {id halt} : Uncounted x u w (Prepare.named e pc id n halt) := by
  rintro _ _ ⟨_,_,_,_,rfl|⟨rfl,_⟩⟩ <;> cases halt <;>
    simp [Link.mark,commits,Port.fp,syncEvs,StepOut.fail,meetEv,barEvs]

theorem barrier : Uncounted x u w (Prepare.barrier e pc) := by
  rintro _ _ ⟨_,_,_,_,rfl|⟨rfl,_⟩⟩ <;>
    simp [Link.mark,commits,Port.fp,syncEvs,StepOut.fail,meetEv,barEvs]

theorem collective {arg f} : Uncounted x u w (Matrix.collective e pc arg f) := by
  rintro _ _ ⟨_,_,_,_,_,_,_,rfl|⟨rfl,_⟩⟩ <;>
    simp [Link.mark,commits,Port.fp,syncEvs,StepOut.fail,meetEv]

theorem product {op} : Uncounted x u w (multiply pc x op fp fp') := by
  rintro _ _ ⟨_,_,_,_,rfl⟩; exact ⟨rfl,fun _ => rfl⟩

theorem selected (h : Uncounted x u w b) : Track x u l w d (only e winner b) d := by
  unfold only
  split
  · exact .cons h.step .nil
  exact .nil

theorem scores {st} : Track x u l w d (Matrix.scores e winner pc x a st) d := by
  refine .cons meeting.step (.cons fence.step (track ?_))
  intro y hy
  obtain ⟨i,_,mem⟩ := List.mem_flatMap.mp hy
  unfold only at mem
  split at mem
  · obtain rfl := List.mem_singleton.mp mem
    exact product
  contradiction

end Uncounted
end Lachesis.FA4SplitContext.Soft.Feed
#print axioms Lachesis.FA4SplitContext.Soft.Feed.Uncounted.scores
