import Proofs.Snapshot.Shared.Protocol.Trace
import Proofs.Kit.Copy

/-!
# A release fence before an asynchronous operation

A thread in the issuing CTA obtains the fence's effects with its
acquiring wait. This also orders earlier issues from other destinations
of the multicast, even though each has a distinct completion. A wait in
another CTA obtains what a fence of the issuer's own shared memory released.
-/
namespace Lachesis.Protocol
open Exec

variable {I : Ids} [I.One] {E : Type} {G : Exec I E} {w q f i : E}
  {t t' : I.Th} {r s a : I.Rec} {k l m : Nat}

variable {fp : List I.Loc} {tx : Int} {count : Nat} {v u : Val} {p : Bool} {op : AsyncOp} {o : Fence} {sc : Scope}

/-- A releasing fence before the issue synchronizes with the wait that observes the operation's completion. -/
private theorem Carries.synced (path : Carries G w q)
    (fence : G.ev f = .own t r k (.fence o)) (releases : G.rel f)
    (issue : G.ev i = .own t s l (.issue op)) (operation : op ≠ .cpArrive)
    (post : G.ev w = .unit i (.signal fp (.mb count tx) v))
    (wait : G.ev q = .own t' a m (.acc ⟨fp,.read (.strong .acquire sc) (.wait (.parity p)) u⟩))
    (before : G.po f i) (dest : G.ctaOf w = G.ctaOf q)
    (there : G.ScopeIncludes f q) (back : G.ScopeIncludes q f) (generic : G.proxy f = G.proxy q) : G.Sync f q := by
  classical
  have strongW : G.strong w := by rw [strong,scope?,acc?,post]; rfl
  have strongQ : G.strong q := by rw [strong,scope?,acc?,wait]; rfl
  have pair : G.MorallyStrong w q := MorallyStrong.of_strong strongW strongQ dest
    (by rw [proxy,proxy,post,wait]; rfl) (by rw [Exec.fp,Exec.fp,post,wait]; rfl)
  refine ⟨.inr ⟨w,q,⟨releases,.inr ⟨strongW,.inr ⟨?_,i,?_,?_,before⟩⟩⟩,
    path.observes pair,⟨heads_own wait (by simp [Op.readOp]) fun _ => rfl,?_,.inl rfl⟩⟩,
    ⟨.inr ⟨there,back⟩,generic,fun mem => ?_⟩,?_⟩
  · simp [Writes,acc?,fence]
  · rw [issueOf,post]
  · simpa [asyncOp,issue] using operation
  · rw [Exec.acq,acc?,wait]; rfl
  · simp [IsMemOp,Reads,Writes,acc?,fence] at mem
  rintro rfl
  cases fence.symm.trans wait

theorem Carries.fenced (path : Carries G w q)
    (rel : G.ev f = .own t r k (.fence (.thread .release .cta)))
    (issue : G.ev i = .own t s l (.issue op)) (operation : op ≠ .cpArrive)
    (post : G.ev w = .unit i (.signal fp (.mb count tx) v))
    (wait : G.ev q = .own t' a m (.acc ⟨fp,.read (.strong .acquire sc) (.wait (.parity p)) u⟩))
    (before : G.po f i) (dest : G.ctaOf w = G.ctaOf q) (same : G.ctaOf f = G.ctaOf q) :
    G.BasePath f q :=
  (path.synced rel (by rw [Exec.rel,rel]; rfl) issue operation post wait before dest
    (by rw [ScopeIncludes,scope?,rel]; exact same)
    (by rw [ScopeIncludes,scope?,acc?,wait]; cases sc <;> first | exact same.symm | exact congrArg G.clu same.symm | trivial | exact (by simp : G.deviceOf q = G.deviceOf f))
    (by rw [proxy,proxy,rel,wait])).base
    (by simp [IsRestrictedFence,rel]) (not_restrictedFence_acc wait)

/-- A fence restricted to its CTA's shared memory carries only the operations on that memory which reach it, but it
carries them to a wait in any CTA of the cluster. -/
theorem Carries.restricted_issue {c : Bool} {x : E} (path : Carries G w q)
    (rel : G.ev f = .own t r k (.fence (.restricted (.sharedCta c))))
    (issue : G.ev i = .own t s l (.issue op)) (operation : op ≠ .cpArrive)
    (post : G.ev w = .unit i (.signal fp (.mb count tx) v))
    (wait : G.ev q = .own t' a m (.acc ⟨fp,.read (.strong .acquire .cluster) (.wait (.parity p)) u⟩))
    (before : G.po f i) (dest : G.ctaOf w = G.ctaOf q) (same : G.cluOf f = G.cluOf q)
    (mem : G.IsMemOp x) (home : ∀ l, G.In x l → G.space l = .shared ∧ G.home l = G.ctaOf f)
    (reach : G.BaseCause x f) : G.BaseCause x q :=
  reach.trans (.single (.inr (.inl ⟨path.synced rel (by rw [Exec.rel,rel]; rfl) issue operation post wait before dest
      (by rw [ScopeIncludes,scope?,rel]; exact same)
      (by rw [ScopeIncludes,scope?,acc?,wait]; exact same.symm)
      (by rw [proxy,proxy,rel,wait]),
    by rw [Restricts,rel]; exact ⟨mem,home⟩,restricts_all (not_restrictedFence_acc wait) x⟩)))

end Lachesis.Protocol
