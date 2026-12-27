import Kernels.SparseAttention.MemoryMatrix
import Kernels.SparseAttention.Rotary

/-! # Rotary input copies

Tile zero additionally acquires the return of the query area.
Each later tile reuses the rotary area after the preceding QK. -/

namespace Lachesis.SparseAttention.Memory
open Front

variable {k : KLaunch} {d : KDecoded} {runs : Thread k → List Rec}
    {t : Thread k} {q : Tree} {s : Cursor} {r p I i j l n c : Nat} {P : Sites}

def rotaryBlock (p I j : Nat) : Nat → Cursor :=
  if j = 0 then fun g => ⟨some (.wait 229424 (p+1)),g,0,false⟩ else
    fun g => ⟨some (.wait 229456 (I+j)),g,0,false⟩

def Copied (runs : Thread k → List Rec) (t : Thread k) : Sites := fun s tick x =>
  10 ≤ wp t ∧ t.2.val-320 < 64 ∧ tick = none ∧
  ∃ r p I, Visit k t.1 0 0 (tasks k runs t.1) r p I ∧
    ∃ j < tiles k r, ∃ g < 8, s = rotaryBlock p I j g ∧
      Effect none x (Tree.rotaryCopy k t.1 (t.2.val-320) g
        (slot k r (Rotary.index j (t.2.val-320) g)) .done)

namespace Checks

private theorem rotaryArrive (more : ∀ s, Checks P s q) :
    Checks P s (Tree.rotaryArrive c i l q) := by
  refine mark rfl (.away rfl (by omega)) ?_ (fun _ _ => more _)
  rintro _ _ _ _ rfl
  refine ⟨by simp [Stages],?_,by simp⟩
  intro st hs a ha
  obtain rfl := List.mem_singleton.mp hs
  obtain rfl := List.mem_singleton.mp ha
  exact ⟨Clean.bank (by decide),by simp [Access.signal,mb,smBytesAt,sm]⟩

private theorem rotaryTile (h : Setup k d) (hr : r < rows k)
    (hw : 10 ≤ wp t) (hl : t.2.val-320 < 64) (hj : j < tiles k r)
    (vis : Visit k t.1 0 0 (tasks k runs t.1) r p I)
    (more : ∀ s, Checks (Copied runs t) s q) :
    Checks (Copied runs t) s (Tree.rotaryTile k t.1 r (t.2.val-320) p I j q) := by
  have copies : Checks (Copied runs t) (rotaryBlock p I j 0)
      (Tree.rotaryCopies k t.1 r (t.2.val-320) j (Tree.rotaryArrive t.1 (I+j) (t.2.val-320) q)) := by
    refine batch (pos := rotaryBlock p I j) ?_ (rotaryArrive more)
    intro g hg _ rest
    refine emit rfl (fun _ ev => ⟨hw,hl,rfl,r,p,I,vis,j,hj,g,hg,rfl,ev⟩) ?_ (fun _ _ => rest)
    rintro _ _ _ _ rfl
    unfold rotaryBlock
    split <;> rfl
  have := h.tiles_le hr
  unfold Tree.rotaryTile Tree.rotarySlots
  refine batch (pos := fun _ => s) (fun _ _ _ rest => slots h hr
    (by unfold Rotary.index; omega) rest) (wait (by decide) ?_)
  unfold rotaryBlock at copies
  split
  · rename_i eq
    rw [ite_eq_left eq] at copies
    exact wait (by decide) (fence copies)
  · rename_i ne
    rw [ite_eq_right ne] at copies
    exact fence copies

theorem rotary (h : Setup k d) (jobs : Jobs k t.1 (tasks k runs t.1)) (hw : 10 ≤ wp t) :
    Checks (Copied runs t) s (Tree.rotary t (tasks k runs t.1)) := by
  have hl : t.2.val-320 < 64 := by have := h.thread t; omega
  refine param (param (param (param (param (param (param ?_))))))
  suffices ∀ r xs p I, Jobs k r xs → r < rows k →
      (∀ a b c, Visit k r p I xs a b c → Visit k t.1 0 0 (tasks k runs t.1) a b c) →
      ∀ s, Checks (Copied runs t) s (Tree.rotaryRows k t.1 (t.2.val-320) r p I xs) from
    this _ _ _ _ jobs (h.cta t) (fun _ _ _ v => v) _
  intro r xs p I js
  induction js generalizing p I with
  | stop =>
    intro hr cast s
    rw [Tree.rotaryRows]
    exact count h hr (allBatch (fun _ hj _ rest _ =>
      rotaryTile h hr hw hl hj (cast _ _ _ .here) rest) (fun _ => response exit) _)
  | next _ ans valid _ ih =>
    intro hr cast s
    rw [Tree.rotaryRows,ans]
    exact count h hr (allBatch (fun _ hj _ rest _ =>
      rotaryTile h hr hw hl hj (cast _ _ _ .here) rest)
      (fun _ => response (ih _ _ valid (fun _ _ _ v => cast _ _ _ (.later ans v)) _)) _)

end Checks
end Lachesis.SparseAttention.Memory
#print axioms Lachesis.SparseAttention.Memory.Checks.rotary
