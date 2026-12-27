import Kernels.SparseAttention.SharedOBatch
import Kernels.SparseAttention.SharedOFinish

/-! # The output wait opens the window, the CLC transition drains sends -/

namespace Lachesis.SparseAttention.Memory.Panel.Checks
open Front

variable {k : KLaunch} {d : KDecoded} {H : History k d} {t : Thread k}
    {x y z j i w a r m p I pc : Nat} {q : Tree} {s : Frame} {b : Bool}
    {next : Told → Pick → Tree} {f : Nat → Nat}

theorem drain (more : Checks H t (base x y) q) :
    Checks H t (rowEnd x y) (Tree.drain q) := by
  refine .ask ?_ (fun _ _ => more)
  rintro _ _ _ _ rfl
  refine ⟨⟨by simp [Accesses,Spot],by simp [Chunk],by simp [Bulk],by simp [Bell],by simp⟩,
    fun _ => ?_⟩
  apply changeFrame
  · simp [Quiet,Named.Mark]
  · rfl
  · rfl
  · exact fun _ => .inr ⟨rfl,by simp [Chunk]⟩
  · exact .inr ⟨by simp [Bulk],.inr (.inr ⟨rfl,rfl,rfl⟩)⟩
  · exact trivial

private theorem close (more : Checks H t (rowEnd (2*(i+1)) (i+1+5*(p+1))) q) :
    Checks H t (batch i p 4 0 true) (Tree.oCommit q) := by
  refine .ask ?_ (fun _ _ => more)
  rintro _ _ _ _ rfl
  refine ⟨⟨by simp [Accesses,Spot],by simp [Chunk],by simp [Bulk],by simp [Bell],by simp⟩,
    fun _ => ?_⟩
  apply changeFrame
  · simp [Quiet,Named.Mark]
  · rfl
  · simp [batch,rowEnd] <;> omega
  · exact fun _ => .inr ⟨rfl,by simp [Chunk]⟩
  · exact .inr ⟨by simp [Bulk],.inr (.inl ⟨rfl,rfl⟩)⟩
  · exact trivial

private theorem opening (more : Checks H t (batch i p 0 0 true) q) :
    Checks H t (ready i p) (Tree.fence (.proxy (.sp .shared)) q) := by
  refine .ask ?_ (fun _ _ => more)
  rintro _ _ _ _ rfl
  refine ⟨⟨by simp [Accesses,Spot],by simp [Chunk],by simp [Bulk],by simp [Bell],by simp⟩,
    fun _ => ?_⟩
  apply changeFrame
  · simp [Quiet,Named.Mark]
  · rfl
  · rfl
  · exact fun _ => .inl rfl
  · exact .inl rfl
  · exact ⟨rfl,by simp [Door],.inl ⟨rfl,rfl,rfl,rfl,rfl⟩⟩

private theorem beginOutput (more : Checks H t (ready i p) q) :
    Checks H t (base (2*(i+1)) (i+1+5*p+1))
      (Tree.wait t.1 (229464+8*(i%3)) (i/3+1) q) := by
  refine .ask ?_ (fun _ _ => more)
  rintro _ _ _ _ rfl
  refine ⟨⟨by simp [Accesses,Spot,Weak],by simp [Chunk],by simp [Bulk],by simp [Bell],by simp⟩,
    fun _ => ?_⟩
  apply changeFrame
  · simp [Quiet,Named.Mark]
  · rfl
  · rfl
  · exact fun _ => .inr ⟨rfl,by simp [Chunk]⟩
  · exact .inr ⟨by simp [Bulk],.inl rfl⟩
  · exact .inl rfl

theorem row (hw : wp t < 4) (vis : AtRow H t r p I)
    (more : Checks H t (rowEnd (2*(I+tiles k r)) (I+tiles k r+5*(p+1))) q) :
    Checks H t (rowEnd (2*I) (I+5*p)) (Tree.softRow t r p I q) := by
  refine param (length (drain (arrive rfl rfl (.inl rfl)
    (tilesLoop hw fun _ _ _ => terminal fun _ _ => ?_))))
  let B := I+tiles k r-1
  have eq : I+tiles k r = B+1 := by unfold B tiles; omega
  have ending : Checks H t (batch B p 4 0 true) (Tree.oCommit q) := by
    apply close
    rw [← eq]
    exact more
  have output : ∀ live a, Checks H t (base (2*(B+1)) (B+1+5*p+1)) (Tree.output t r B live a q) := by
    intro live a
    exact beginOutput (opening (fence (loop (frame := fun j => batch B p j 0 true)
      (fun _ hj _ tail => unitBatch hw vis hj tail) ending)))
  rw [← eq] at output
  exact output _ _

end Lachesis.SparseAttention.Memory.Panel.Checks
#print axioms Lachesis.SparseAttention.Memory.Panel.Checks.row
