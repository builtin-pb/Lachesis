import Kernels.FA4SplitContext.CorrChainBits

/-! # Pipeline order on a fixed accumulator rectangle
The two products can belong to different key tiles. The PTX ordering
rule uses only issue order and agreement on the destination, shape and
accumulator layout. The read of an instruction precedes its own write by
dependency, separately from this rule. -/
namespace Lachesis.FA4SplitContext.Tile.Matrix
open Front Flow Exec
open Soft.Feed (Commit)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {w e r z q : H.E} {x col n j u : Nat}
  {P Q : ProductEvents H}

theorem ProductAt.writes (p : ProductAt H x col n P) : H.X.Writes P.write := by
  rw [Writes,acc?,p.stored]; rfl

theorem ProductAt.output (p : ProductAt H x col n P) : H.X.wv P.write=.num P.packed := by
  rw [wv,acc?,p.stored]

theorem Accumulated.reads (a : Accumulated H x col n P) : H.X.Reads P.acc := by
  unfold Accumulated at a
  rw [Exec.Reads,acc?,a]; rfl

theorem Accumulated.pure (a : Accumulated H x col n P) : ¬H.X.Writes P.acc := by
  unfold Accumulated at a
  rw [Writes,acc?,a]
  intro h;cases h

theorem ProductAt.same (p : ProductAt H x col n P) (a : Accumulated H x col n P) :
    H.X.SameUnit P.write P.acc := by
  unfold Accumulated at a
  exact ⟨P.issue,by rw [issueOf,p.stored],by rw [issueOf,a]⟩

theorem ProductAt.async (p : ProductAt H x col n P) :
    H.X.asyncOp P.issue=some (.mma col (128,n) false) := by
  obtain ⟨_,_,_,issue⟩ := p.issued
  rw [asyncOp,issue]

theorem ProductAt.issue_write (p : ProductAt H x col n P) :
    H.X.IssueEdge P.issue P.write :=
  ⟨by rw [obj,acc?,p.stored];rfl,by rw [issueOf,p.stored]⟩

theorem Accumulated.issue_read (a : Accumulated H x col n P) :
    H.X.IssueEdge P.issue P.acc := by
  unfold Accumulated at a
  exact ⟨by rw [obj,acc?,a];rfl,by rw [issueOf,a]⟩

theorem ProductAt.write_write (p : ProductAt H x col n P) (q : ProductAt H x col n Q)
    (po : H.X.po P.issue Q.issue) : H.X.BasePath P.write Q.write := by
  refine Pipe.base ⟨_,_,_,_,⟨p.issue_write.2,p.async⟩,⟨q.issue_write.2,q.async⟩,po,?_,by nofun⟩
  simp [pipes,Exec.operand?,acc?,p.stored,q.stored,Op.operand?]

theorem ProductAt.write_read (p : ProductAt H x col n P) (q : ProductAt H x col n Q)
    (a : Accumulated H x col n Q) (po : H.X.po P.issue Q.issue) :
    H.X.BasePath P.write Q.acc := by
  refine Pipe.base ⟨_,_,_,_,⟨p.issue_write.2,p.async⟩,⟨a.issue_read.2,q.async⟩,po,?_,by nofun⟩
  unfold Accumulated at a
  simp [pipes,Exec.operand?,acc?,p.stored,a,Op.operand?]

theorem ProductAt.read_write (p : ProductAt H x col n P) (q : ProductAt H x col n Q)
    (a : Accumulated H x col n P) (po : H.X.po P.issue Q.issue) :
    H.X.BasePath P.acc Q.write := by
  refine Pipe.base ⟨_,_,_,_,⟨a.issue_read.2,p.async⟩,⟨q.issue_write.2,q.async⟩,po,?_,by nofun⟩
  unfold Accumulated at a
  simp [pipes,Exec.operand?,acc?,a,q.stored,Op.operand?]

theorem ProductAt.reported (p : ProductAt H x col n P)
    (edge : H.X.IssueEdge P.issue e)
    (post : Commit H x u j w) (who : H.X.issueOf w = some q)
    (po : H.X.po P.issue q) : H.X.CompletedBy e w := by
  obtain ⟨_,_,_,_,_,_,_,signal⟩ := post
  rw [issueOf,signal.event] at who
  cases Option.some.inj who
  exact Issued.reported ⟨edge.2,p.async⟩ edge.1 rfl po
    (by rw [asyncOp,signal.issuer]) (by rw [issueOf,signal.event])

end Lachesis.FA4SplitContext.Tile.Matrix
#print axioms Lachesis.FA4SplitContext.Tile.Matrix.ProductAt.write_read
#print axioms Lachesis.FA4SplitContext.Tile.Matrix.ProductAt.reported
