import Proofs.Snapshot.Shared.Protocol.Trace
import Proofs.Kit.LemSync

/-!
# Returning shared storage through a cluster credit

A relaxed arrive and a relaxed wait carry the two restricted fences.
The release can protect both a local read and a remotely issued
asynchronous write whose completion the reader observed. Only events
on bytes in the releasing thread's CTA are eligible.
-/
namespace Lachesis.Protocol
open Exec

variable {I : Ids} [I.One] {E : Type} {G : Exec I E} {w q f g x y i : E}
  {t t' : I.Th} {r s a b : I.Rec} {k l m n : Nat}

theorem Carries.restricted {fp : List I.Loc} {tx : Int} {v u : Val} {p : Bool}
    (path : Carries G w q)
    (rel : G.ev f = .own t r k (.fence (.restricted (.sharedCta true))))
    (post : G.ev w = .own t s l (.acc ⟨fp,
      .rmw (.strong (.relaxed,.relaxed) .cluster) (.mb 1 tx) (some .ret) v⟩))
    (wait : G.ev q = .own t' a m
      (.acc ⟨fp,.read (.strong .relaxed .cluster) (.wait (.parity p)) u⟩))
    (acq : G.ev g = .own t' b n (.fence (.restricted (.sharedCluster true))))
    (before : G.po f w) (after : G.po q g) (same : G.cluOf f = G.cluOf g) : G.Sync f g := by
  have cl : G.cluOf w = G.cluOf q := by
    simpa only [cluOf,ctaOf,thOf,post,wait,rel,acq] using same
  have pair : G.MorallyStrong w q := by
    apply MorallyStrong.of_acc post wait
    refine .inr ⟨?_,?_⟩
    · rw [ScopeIncludes,scope?,acc?,post]; exact cl
    · rw [ScopeIncludes,scope?,acc?,wait]; exact cl.symm
  refine ⟨.inr ⟨w,q,⟨?_,.inr ⟨?_,.inl ⟨before,.inl ?_⟩⟩⟩,path.observes pair,
    ⟨?_,?_,.inr ⟨?_,after,.inl ?_⟩⟩⟩,⟨.inr ⟨?_,?_⟩,?_,fun mem => ?_⟩,?_⟩
  · rw [Exec.rel,rel]; rfl
  · rw [strong,scope?,acc?,post]; rfl
  · simp [Writes,acc?,rel]
  · exact heads_own wait (by simp [Op.readOp]) fun _ => rfl
  · rw [Exec.acq,acq]
  · rw [strong,scope?,acc?,wait]; rfl
  · simp [Reads,acc?,acq]
  · rw [ScopeIncludes,scope?,rel]; exact same
  · rw [ScopeIncludes,scope?,acq]; exact same.symm
  · rw [proxy,proxy,rel,acq]
  · simp [IsMemOp,Reads,Writes,acc?,rel] at mem
  · rintro rfl; cases rel.symm.trans acq

/-- After the hand-back, a new asynchronous operation is ordered
after each earlier read or fill released by the returning CTA. -/
theorem return_before
    (rel : G.ev f = .own t r k (.fence (.restricted (.sharedCta true))))
    (acq : G.ev g = .own t' b n (.fence (.restricted (.sharedCluster true))))
    (sync : G.Sync f g) (through : G.BasePath g i) (issue : G.IssueEdge i y)
    (fence : G.ProxyFence f g y) (asy : G.proxy y = .async) (dst : G.ctaOf y = G.ctaOf f)
    (mem : G.IsMemOp x)
    (localAt : ∀ l, G.In x l → G.space l = .shared ∧ G.home l = G.ctaOf f)
    (before : G.BaseCause x f)
    (proxy : G.proxy x = .generic ∨ G.proxy x = .async ∧ G.ctaOf x = G.ctaOf f)
    (ne : x ≠ y) : G.Cause x y := by
  have same : G.cluOf f = G.cluOf g := by
    rcases sync.2.1.1 with ⟨_,_,_,_,_,_,_,eq,other⟩|⟨hf,_⟩
    · cases rel.symm.trans eq
      cases acq.symm.trans other
      simp only [cluOf,ctaOf,thOf,rel,acq]
    · rw [ScopeIncludes,scope?,rel] at hf; exact hf
  have step : G.Along x f g := .single (.inr (.inl ⟨sync,by rw [Restricts,rel]; exact ⟨mem,localAt⟩,by
    rw [Restricts,acq]
    exact ⟨mem,fun l hl => ⟨(localAt l hl).1,(congrArg G.clu (localAt l hl).2).trans same⟩⟩⟩))
  have tail := BasePath.along (through.trans issue.base) x
  refine .inl ⟨ne,?_⟩
  rcases proxy with generic | ⟨async,cta⟩
  · exact .inr ⟨f,before,.inl generic,.inr ⟨f,g,fence,.inl ⟨by simp,.refl⟩,step,tail⟩⟩
  · exact .inl ⟨(before.trans step).trans tail,async.trans asy.symm,cta.trans dst.symm,by simp⟩

end Lachesis.Protocol
