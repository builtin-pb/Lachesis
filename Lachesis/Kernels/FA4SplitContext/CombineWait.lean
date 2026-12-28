import Proofs.Kit.Commit

/-! # Copies in combine

C294 and each loop wait allow three groups to remain pending. For C294
the four commits are C234,274,283,293. For a vector consumed at k they
are the commits for k through k+3, counting also a skipped candidate's
empty group. Plain cp.async uses the generic proxy. C626 only needs one
commit to drain every copy that has not yet been consumed.
-/

namespace Lachesis.FA4SplitContext.Combine
open Exec

variable {I : Ids} {E : Type} {G : Exec I E} {x i w y : E}
  {t : I.Th} {r : I.Rec} {k : Nat}

/-- A wait-group completion. Applies both to the read of a partial in
global memory and to the corresponding fill of shared memory. -/
theorem copied {n : Nat} (issued : G.Issued x i .cpAsync) (plain : G.obj x = false)
    (wait : G.ev w = .own t r k (.asyncWait (.group false n)))
    (commits : G.CommitsBetween false i w (n+1)) : G.CompletedBy x w :=
  ⟨plain, .inr ⟨i,.cpAsync,issued,by simpa [TrackedByArm,wait] using commits⟩⟩

theorem four_commits {a b c d : E}
    (ha : G.IsCommitGroup false a) (hb : G.IsCommitGroup false b)
    (hc : G.IsCommitGroup false c) (hd : G.IsCommitGroup false d)
    (p : G.po i a) (q : G.po a b) (u : G.po b c) (v : G.po c d) (s : G.po d w) :
    G.CommitsBetween false i w 4 :=
  ⟨a,p,ha,b,q,hb,c,u,hc,d,v,hd,s⟩

variable {fp : List I.Loc} {src : E}

private theorem cp_proxy
    (fill : G.ev x = .unit i ⟨fp,.copy src⟩) (issue : G.asyncOp i = some .cpAsync) :
    G.proxy x = .generic := by
  simp [proxy,fill,issue,Op.operand?,AsyncOp.asyncProxy,AsyncOp.bulk,AsyncOp.tcgen05,AsyncOp.committed]

/-- Supply the path from the wait to the read. For the ring this is
ordinary program order. For a copied log it goes through barrier C295. -/
theorem fill_before (fill : G.ev x = .unit i ⟨fp,.copy src⟩)
    (issue : G.asyncOp i = some .cpAsync)
    (wait : G.ev w = .own t r k (.asyncWait (.group false 3)))
    (commits : G.CommitsBetween false i w 4)
    (path : G.BasePath w y) (ne : x ≠ y) (py : G.proxy y = .generic)
    (addr : G.address x = G.address y := by simp) : G.Cause x y := by
  have done : G.CompletedBy x w := copied ⟨by simp [issueOf,fill],issue⟩
    (by simp [obj,acc?,fill,Op.obj]) wait commits
  exact (done.reach.path path).cause ne (cp_proxy fill issue) py addr

/-- A later copy of the same 16-byte ring slot cannot overtake the
ordinary load of its old contents. No proxy fence is required. -/
theorem before_fill (fill : G.ev x = .unit i ⟨fp,.copy src⟩)
    (issue : G.asyncOp i = some .cpAsync) (p : G.po y i)
    (read : G.tcgen05 y = false) (py : G.proxy y = .generic) (h : G.Admitted)
    (addr : G.address y = G.address x := by simp) : G.Cause y x := by
  have edge : G.IssueEdge i x :=
    ⟨by simp [obj,acc?,fill,Op.obj], by simp [issueOf,fill]⟩
  have pc : G.tcgen05 i = false := (tcgen05_of_asyncOp issue).trans rfl
  exact h.base_cause ((CausalPo.ordinary p read pc).base.trans edge.base) py (cp_proxy fill issue) addr

end Lachesis.FA4SplitContext.Combine
