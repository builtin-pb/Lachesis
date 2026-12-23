import Proofs.Snapshot.Shared.Protocol.Shared
import Proofs.Snapshot.Shared.Protocol.Trace
import Proofs.Kit.LemSync
import Proofs.Kit.Copy

/-! # Orders through an mbarrier, whatever the wait's scope

A returned acquiring wait `q` of the word's own CTA read the word after the signal `w` (`Protocol.Carries`). `heard`: so the
signal, and with it the work it completes, comes before the wait. `passed`: a release fence before the signal's issue
synchronizes with the wait, if the scope of each reaches the other. `relay`: what such a fence releases, all that comes before
it or its class, comes before what the waiting thread issues next. -/
namespace Lachesis.Protocol
open Exec

variable {I : Ids} [I.One] {E : Type} {G : Exec I E} {w q f i j x y s' : E} {t t' : I.Th} {r a : I.Rec} {k m n : Nat} {tx : Int}
  {fp : List I.Loc} {odd : Bool} {sc : Scope} {v u : Val} {op : AsyncOp}

section
variable (post : G.ev w = .unit i (.signal fp (.mb n tx) v)) (wait : G.ev q = .own t a m (.acc ⟨fp,.read (.strong .acquire sc) (.wait (.parity odd)) u⟩))
  (here : G.ctaOf w = G.ctaOf q)
include post wait here

theorem signal_pair : G.MorallyStrong w q := by
  classical
  exact MorallyStrong.of_strong (by rw [strong,scope?,acc?,post]; rfl) (by rw [strong,scope?,acc?,wait]; rfl) here
    (by rw [proxy,proxy,post,wait]; rfl) (by rw [Exec.fp,Exec.fp,post,wait]; rfl)

theorem Carries.heard (path : Carries G w q) : G.BasePath w q := by
  classical
  have pair := signal_pair post wait here
  have writes : G.Writes w := by rw [Exec.Writes,acc?,post]; rfl
  exact (LemSync.handoff_sync writes (by rw [Exec.rel,Exec.acc?,post]; rfl) wait (by rw [Exec.acq,Exec.acc?,wait]; rfl)
    (path.observes pair) pair).base (LemSync.not_restrictedFence_of_writes writes) (not_restrictedFence_acc wait)

theorem Carries.passed (path : Carries G w q) {c : Fence} (rel : G.ev f = .own t' r k (.fence c)) (releases : G.rel f)
    (issue : G.asyncOp i = some op) (legal : op ≠ .cpArrive) (before : G.po f i) (out : G.ScopeIncludes f q) (back : G.ScopeIncludes q f) :
    G.Sync f q := by
  refine ⟨.inr ⟨w,q,⟨releases,.inr ⟨?_,.inr ⟨?_,i,?_,?_,before⟩⟩⟩,path.observes (signal_pair post wait here),
    ⟨heads_own wait (by simp [Op.readOp]) fun _ => rfl,?_,.inl rfl⟩⟩,⟨.inr ⟨out,back⟩,?_,fun mem => ?_⟩,?_⟩
  · rw [strong,scope?,acc?,post]; rfl
  · simp [Writes,acc?,rel]
  · rw [issueOf,post]
  · simpa [issue] using legal
  · rw [Exec.acq,acc?,wait]; rfl
  · rw [proxy,proxy,rel,wait]
  · simp [IsMemOp,Reads,Writes,acc?,rel] at mem
  · rintro rfl; cases rel.symm.trans wait
end

theorem relay {o : Op Empty .thread} (done : G.CompletedBy x s') (path : G.BasePath s' f) (sync : G.Sync f q)
    (wait : G.ev q = .own t a m (.acc ⟨fp,o⟩)) (all : G.IsRestrictedFence f → G.Restricts f x) (after : G.BasePath q j)
    (issue : G.IssueEdge j y) : G.BaseCause x y := by
  classical
  have of : G.Restricts f x := if res : G.IsRestrictedFence f then all res else restricts_all res x
  exact ((done.reach.path path).trans (.single (.inr (.inl ⟨sync,of,restricts_all (not_restrictedFence_acc wait) x⟩)))).path (after.trans issue.base)

end Lachesis.Protocol
