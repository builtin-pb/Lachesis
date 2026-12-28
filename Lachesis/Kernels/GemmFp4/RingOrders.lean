import Kernels.GemmFp4.Shared
import Proofs.Kit.LemSync
import Proofs.Kit.Copy

/-! # Orders through an mbarrier, whatever the wait's scope

`signal_heard`: a copy's signal, and with it the work it completes, comes before the acquiring wait `q` of the word's own CTA that
returned on it. `relay`: a thread that heard of the work in its own CTA, crosses a release fence and arrives on a word of the other CTA
puts the work before what the thread waiting there issues next, though its arrive releases nothing. -/
namespace Lachesis.GemmFp4
open Exec

variable {I : Ids} [I.One] {E : Type} {G : Exec I E} {w q f i j x y s' : E} {t t' : I.Th} {r r' a : I.Rec} {k m n : Nat} {tx : Int}
  {fp : List I.Loc} {odd : Bool} {sc : Scope} {v u : Val}

theorem signal_heard (post : G.ev w = .unit i (.signal fp (.mb n tx) v)) (wait : G.ev q = .own t a m (.acc ⟨fp,.read (.strong .acquire sc) (.wait (.parity odd)) u⟩))
  (here : G.ctaOf w = G.ctaOf q) (path : G.MorallyStrong w q → G.Obs w q) : G.BasePath w q := by
  classical
  have pair : G.MorallyStrong w q := .of_strong (by rw [strong,scope?,acc?,post]; rfl) (by rw [strong,scope?,acc?,wait]; rfl) here
    (by rw [proxy,proxy,post,wait]; rfl) (by rw [Exec.fp,Exec.fp,post,wait]; rfl)
  have writes : G.Writes w := by rw [Exec.Writes,acc?,post]; rfl
  exact (LemSync.handoff_sync writes (by rw [Exec.rel,Exec.acc?,post]; rfl) wait (by rw [Exec.acq,Exec.acc?,wait]; rfl)
    (path pair) pair).base (LemSync.not_restrictedFence_of_writes writes) (not_restrictedFence_acc wait)

omit [I.One] in
theorem arrive_passed (post : G.ev w = .own t' r n (.acc ⟨fp,.rmw (.strong (.relaxed,.relaxed) .cluster) (.mb 1 tx) (some .ret) v⟩))
    (wait : G.ev q = .own t a m (.acc ⟨fp,.read (.strong .acquire .cluster) (.wait (.parity odd)) u⟩)) (near : G.cluOf w = G.cluOf q)
    (path : G.MorallyStrong w q → G.Obs w q) {c : Fence} (rel : G.ev f = .own t' r' k (.fence c)) (releases : G.rel f)
    (before : G.po f w) (out : G.ScopeIncludes f q) (back : G.ScopeIncludes q f) : G.Sync f q := by
  have pair : G.MorallyStrong w q := .of_acc post wait (.inr ⟨by rw [ScopeIncludes,scope?,acc?,post]; exact near,
    by rw [ScopeIncludes,scope?,acc?,wait]; exact near.symm⟩)
  have silent : ¬G.Writes f := by simp [Writes,acc?,rel]
  refine ⟨.inr ⟨w,q,⟨releases,.inr ⟨by rw [strong,scope?,acc?,post]; rfl,.inl ⟨before,.inl silent⟩⟩⟩,path pair,
    ⟨heads_own wait (by simp [Op.readOp]) fun _ => rfl,by rw [Exec.acq,acc?,wait]; rfl,.inl rfl⟩⟩,⟨.inr ⟨out,back⟩,?_,fun mem => ?_⟩,?_⟩
  · rw [proxy,proxy,rel,wait]
  · simp [IsMemOp,Reads,Writes,acc?,rel] at mem
  · rintro rfl; cases rel.symm.trans wait

omit [I.One] in
theorem relay {o : Op Empty .thread} (done : G.CompletedBy x s') (path : G.BasePath s' f) (sync : G.Sync f q)
    (wait : G.ev q = .own t a m (.acc ⟨fp,o⟩)) (all : G.IsRestrictedFence f → G.Restricts f x) (after : G.BasePath q j)
    (issue : G.IssueEdge j y) : G.BaseCause x y := by
  classical
  have of : G.Restricts f x := if res : G.IsRestrictedFence f then all res else restricts_all res x
  exact ((done.reach.path path).trans (.single (.inr (.inl ⟨sync,of,restricts_all (not_restrictedFence_acc wait) x⟩)))).path (after.trans issue.base)

end Lachesis.GemmFp4
