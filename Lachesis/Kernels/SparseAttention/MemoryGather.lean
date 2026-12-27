import Kernels.SparseAttention.MemoryMatrix
import Kernels.SparseAttention.Gather

/-! # Gathers use their own transaction stamp

A skipped half has a complete-tx but issues no transfer. Retaining
the negative skip fact here rules out a conflicting refill on the
intermediate visits of a resident key. -/

namespace Lachesis.SparseAttention.Memory
open Front

variable {k : KLaunch} {d : KDecoded} {runs : Thread k → List Rec}
    {t : Thread k} {q : Tree} {s : Cursor} {r p I i j u n o g : Nat} {P : Sites}

def Gathered (runs : Thread k → List Rec) (t : Thread k) : Sites := fun _ tick x =>
  4 ≤ wp t ∧ wp t < 8 ∧ elected t ∧
  ∃ r p I, Visit k t.1 0 0 (tasks k runs t.1) r p I ∧
    ∃ j < tiles k r, skipped k r j (wp t-4) = false ∧
    ∃ g < 4, ∃ i < 8,
      Effect tick x (Tree.gather k t.1 r j ((I+j)%3) (wp t-4) g i ((I+j)/3) .done)

namespace Checks

private theorem complete (ho : 229488 ≤ o) (more : ∀ s, Checks P s q) :
    Checks P s (Tree.complete i o n u q) := by
  refine mark rfl (.away rfl (by omega)) ?_ (fun _ _ => more _)
  rintro _ _ _ _ rfl
  exact ⟨Stages.one (Clean.bank (by omega)),by simp,by simp⟩

private theorem half (hi : i ≤ 4)
    (site : ∀ s g a tick x, g < 4 → a < 8 →
      Effect tick x (Tree.gather k t.1 r j ((I+j)%3) u g a ((I+j)/3) .done) → P s tick x)
    (more : ∀ s, Checks P s q) :
    ∀ s, Checks P s (Tree.gHalf k t.1 r j ((I+j)%3) u i ((I+j)/3) q) := by
  refine allBatch ?_ more
  intro g hg _ rest
  refine allBatch ?_ rest
  intro a ha _ tail s
  refine .step (.away rfl (by unfold Box.target; omega)) ?_ (fun _ _ _ _ _ => tail _)
  intro m w v x e
  exact .inr (site s g (i+a) _ x hg (by omega) ⟨rfl,m,w,v,e⟩)

private theorem pay (site : ∀ s g i tick x, skipped k r j u = false → g < 4 → i < 8 →
      Effect tick x (Tree.gather k t.1 r j ((I+j)%3) u g i ((I+j)/3) .done) → P s tick x)
    (more : ∀ s, Checks P s q) :
    Checks P s (Tree.gPay k t.1 r j ((I+j)%3) u ((I+j)/3) q) := by
  unfold Tree.gPay
  split
  · exact complete (by unfold Box.target; omega)
      (fun _ => complete (by unfold Box.target; omega) more)
  · rename_i sk
    have live := Bool.eq_false_iff.mpr sk
    exact half (by decide) (fun _ _ _ _ _ => site _ _ _ _ _ live)
      (half (by decide) (fun _ _ _ _ _ => site _ _ _ _ _ live) more) _

private theorem gatherTile (h : Setup k d) (hr : r < rows k) (hj : j < tiles k r)
    (hw : 4 ≤ wp t ∧ wp t < 8) (el : elected t)
    (vis : Visit k t.1 0 0 (tasks k runs t.1) r p I)
    (more : ∀ s, Checks (Gathered runs t) s q) :
    Checks (Gathered runs t) s (Tree.gTile k t.1 r p I (wp t-4) j q) := by
  have credits : ∀ s, Checks (Gathered runs t) s
      (Tree.gPay k t.1 r j ((I+j)%3) (wp t-4) ((I+j)/3) q) :=
    fun _ => pay (fun _ _ _ _ _ live hg hi e =>
      ⟨hw.1,hw.2,el,r,p,I,vis,j,hj,live,_,hg,_,hi,e⟩) more
  have := h.tiles_le hr
  dsimp only [Tree.gTile,Tree.gRead,Tree.gFree]
  refine batch (pos := fun _ => s) (fun _ _ _ rest => slots h hr
    (by unfold Box.first; omega) rest) ?_
  split
  · exact wait (by decide) (wait (by omega) (credits _))
  split
  · exact wait (by decide) (wait (by omega) (credits _))
  · exact wait (by omega) (credits _)

private theorem gatherElect (h : Setup k d) (hr : r < rows k) (hw : 4 ≤ wp t ∧ wp t < 8)
    (vis : Visit k t.1 0 0 (tasks k runs t.1) r p I)
    (more : ∀ s, Checks (Gathered runs t) s q) :
    Checks (Gathered runs t) s (Tree.gElect t (wp t-4) r p I q) := by
  refine elect ?_
  split
  · rename_i el
    refine allBatch (fun j hj _ rest _ => gatherTile h hr hj hw el vis rest) ?_ _
    intro s
    dsimp only [Tree.gDone]
    split
    · exact wait (by decide) (arrive (by decide) (barWarp (more _)))
    · exact arrive (by decide) (barWarp (more _))
  · exact barWarp (more _)

theorem gather (h : Setup k d) (jobs : Jobs k t.1 (tasks k runs t.1))
    (hw : 4 ≤ wp t ∧ wp t < 8) :
    Checks (Gathered runs t) s (Tree.g t (tasks k runs t.1)) := by
  refine shfl (param (param (param (param (param ?_)))))
  suffices ∀ r xs p I, Jobs k r xs → r < rows k →
      (∀ a b c, Visit k r p I xs a b c → Visit k t.1 0 0 (tasks k runs t.1) a b c) →
      ∀ s, Checks (Gathered runs t) s (Tree.gRows t (wp t-4) r p I xs) from
    this _ _ _ _ jobs (h.cta t) (fun _ _ _ v => v) _
  intro r xs p I js
  induction js generalizing p I with
  | stop =>
    intro hr cast s
    rw [Tree.gRows]
    exact count h hr (gatherElect h hr hw (cast _ _ _ .here) (fun _ => response exit))
  | next _ ans valid _ ih =>
    intro hr cast s
    rw [Tree.gRows,ans]
    exact count h hr (gatherElect h hr hw (cast _ _ _ .here)
      (fun _ => response (ih _ _ valid (fun _ _ _ v => cast _ _ _ (.later ans v)) _)))

end Checks
end Lachesis.SparseAttention.Memory
#print axioms Lachesis.SparseAttention.Memory.Checks.gather
