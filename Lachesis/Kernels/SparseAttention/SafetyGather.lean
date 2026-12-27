import Kernels.SparseAttention.SafetyBoxes
import Kernels.SparseAttention.SafetyMeet
import Kernels.SparseAttention.Gather

/-! # Reads of the four gather warps -/

namespace Lachesis.SparseAttention.Safety.Checks
open Front

variable {k : KLaunch} {d : KDecoded} {t : Thread k} {q : Tree}
    {r j p u i g I b c n o : Nat} {xs : List Nat}

private theorem complete (more : Checks k q) : Checks k (Tree.complete c o n u q) :=
  record (fun _ => ⟨Stages.one Clean.bank mb_ne,by simp⟩) more

private theorem half (hi : i ≤ 4) (more : Checks k q) :
    Checks k (Tree.gHalf k c r j b u i p q) :=
  batch (fun _ _ _ rest => batch (fun _ _ _ cont => transferBox (by omega) cont) rest) more

private theorem pay (more : Checks k q) : Checks k (Tree.gPay k c r j b u p q) := by
  unfold Tree.gPay
  split
  · exact complete (complete more)
  · exact half (by decide) (half (by decide) more)

private theorem gatherTile (h : Setup k d) (hr : r < rows k) (hj : j < tiles k r)
    (hw : 4 ≤ wp t ∧ wp t < 8)
    (more : Checks k q) : Checks k (Tree.gTile k t.1 r p I (wp t-4) j q) := by
  have := h.tiles_le hr
  dsimp only [Tree.gTile,Tree.gRead,Tree.gFree]
  refine batch (fun _ _ _ rest => slots hr (by unfold Box.first; omega) rest) ?_
  split
  · exact wait (wait (pay more))
  split
  · exact wait (wait (pay more))
  · exact wait (pay more)

private theorem gatherElect (h : Setup k d) (hr : r < rows k) (hw : 4 ≤ wp t ∧ wp t < 8)
    (more : Checks k q) : Checks k (Tree.gElect t (wp t-4) r p I q) := by
  refine elect ?_
  split
  · refine batch (fun j hj _ rest => gatherTile h hr hj hw rest) ?_
    dsimp only [Tree.gDone]
    split
    · exact wait (arrive (barWarp more))
    · exact arrive (barWarp more)
  · exact barWarp more

theorem gather (h : Setup k d) (jobs : Jobs k t.1 xs) (hw : 4 ≤ wp t ∧ wp t < 8) :
    Checks k (Tree.g t xs) := by
  refine shfl (param (param (param (param (param ?_)))))
  suffices ∀ r xs p I, Jobs k r xs → r < rows k →
      Checks k (Tree.gRows t (wp t-4) r p I xs) from this _ _ _ _ jobs (h.cta t)
  intro r xs p I js
  induction js generalizing p I with
  | stop =>
    intro hr
    rw [Tree.gRows]
    exact count hr (gatherElect h hr hw (response exit))
  | next _ ans valid _ ih =>
    intro hr
    rw [Tree.gRows,ans]
    exact count hr (gatherElect h hr hw (response (ih _ _ valid)))

end Lachesis.SparseAttention.Safety.Checks
#print axioms Lachesis.SparseAttention.Safety.Checks.gather
