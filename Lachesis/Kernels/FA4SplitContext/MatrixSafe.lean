import Kernels.FA4SplitContext.MatrixGateLaw
import Kernels.FA4SplitContext.CorrBarrierLaw
import Kernels.FA4SplitContext.CorrRecorded
import Proofs.Kit.Warp.Protect

/-! # Protection of both named barriers used by the matrix consumers

The per-seat induction defines the arrival updates. Each wait reads an
object state and every noninitial access has the same footprint. -/
namespace Lachesis.FA4SplitContext.Tile.Matrix
open Front Exec Exec.Ring2
open Dispatch (Location)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {done : Prop} {α : Type} {x : α}
  {P : Plan α H.E} {e : H.E} {l : Location}

private theorem object (R : P.Rules H.X) (access : P.Arr x e ∨ P.Wait x e) :
    H.X.Reads e ∧ H.X.obj e := by
  rcases access with arr|⟨_,wait⟩
  · obtain ⟨_,op⟩ := R.modifies arr
    exact ⟨op.reads,op.obj⟩
  rcases R.test wait with ⟨_,a⟩|⟨_,_,_,_,_,_,_,a⟩ <;> exact ⟨(a.returns H.ok).reads,a.obj rfl⟩

theorem protect_barrier (R : P.Rules H.X) (res : H.X.space l=.res)
    (touches : ∀ {e}, ¬H.X.IsInit e → H.X.In e l → P.Arr x e ∨ P.Wait x e) :
    H.X.Protected l done := by
  refine .resource res (fun _ hi hl => object R (touches hi hl)) ?_ ?_ ?_
  · intro a b _ _ hi hj hl hk
    have left := touches hi hl
    have right := touches hj hk
    obtain ⟨z,word⟩ := R.word x ⟨_,left⟩
    have same {w} (h : P.Arr x w ∨ P.Wait x w) : H.X.SameFp w z :=
      h.elim (word.arr _) (word.wait _)
    exact .inr ⟨(object R left).2,(object R right).2,
      fun l => (same left l).trans (same right l).symm⟩
  · intro e hi hl
    rcases touches hi hl with ⟨_,_,arr⟩|wait
    · exact ((R.good H.ok e).arr arr).defined
    obtain ⟨_,test⟩ := R.returns H.ok wait
    exact test.defined
  intro _ e wr hi hl _
  rcases touches hi hl with ⟨_,_,arr⟩|wait
  · obtain ⟨m,_,history⟩ := ((R.good H.ok e).arr arr).history
    rw [history.value]
    cases P.mode x m <;> rfl
  obtain ⟨_,test⟩ := R.returns H.ok wait
  exact (test.readOnly wr).elim

theorem Gate.protect (F : Frame H) (x : Nat) : H.X.Protected (Gate.loc x) done := by
  refine protect_barrier (Gate.rules F) ?_ ((Gate.recordings F).touches (x:=x))
  simp only [Gate.loc,H.graph.space,Launches.prog,Option.bind_some,H.launches]
  rfl

open Corr.Fix in
theorem protect_transpose (F : Frame H) (C : Corr.Fix.Certified H) (x : Nat) :
    H.X.Protected (Transpose.loc x) done := by
  have R := Transpose.recordings F C
  refine protect_barrier R.rules ?_ (R.touches (x:=x))
  simp only [Transpose.loc,H.graph.space,Launches.prog,Option.bind_some,H.launches]
  rfl

end Lachesis.FA4SplitContext.Tile.Matrix
#print axioms Lachesis.FA4SplitContext.Tile.Matrix.Gate.protect
#print axioms Lachesis.FA4SplitContext.Tile.Matrix.protect_transpose
