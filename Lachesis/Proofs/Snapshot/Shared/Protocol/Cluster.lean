import Proofs.Snapshot.Shared.Protocol.Trace
import Proofs.Kit.Copy
import Proofs.Kit.Matrix.Handoff

/-!
# What crosses a cluster handoff

A signal carries the operation it completes, to an acquiring wait of any
scope in its CTA. A commit need not itself release its issuer's earlier
unrelated operations.
-/
namespace Lachesis.Protocol
open Exec

variable {I : Ids} [I.One] {E : Type} {G : Exec I E}
  {w q i : E} {t : I.Th} {a : I.Rec} {m : Nat}
  {fp : List I.Loc} {odd : Bool} {v u : Val} {count : Nat} {tx : Int}

theorem Carries.landed {sc : Scope} (path : Carries G w q)
    (post : G.ev w = .unit i (.signal fp (.mb count tx) v))
    (wait : G.ev q = .own t a m (.acc ⟨fp,.read (.strong .acquire sc) (.wait (.parity odd)) u⟩))
    (dest : G.ctaOf w = G.ctaOf q) : G.MorallyStrong w q ∧ G.Obs w q ∧ G.BasePath w q := by
  classical
  have pair : G.MorallyStrong w q := MorallyStrong.of_strong
    (by rw [strong,scope?,acc?,post]; rfl)
    (by rw [strong,scope?,acc?,wait]; rfl)
    dest (by rw [proxy,proxy,post,wait]; rfl) (by rw [Exec.fp,Exec.fp,post,wait]; rfl)
  have writes : G.Writes w := by rw [Exec.Writes,acc?,post]; rfl
  have rel : G.rel w := by rw [Exec.rel,Exec.acc?,post]; rfl
  have acq : G.acq q := by rw [Exec.acq,Exec.acc?,wait]; rfl
  have obs := path.observes pair
  exact ⟨pair,obs,(LemSync.handoff_sync writes rel wait acq obs pair).base
    (LemSync.not_restrictedFence_of_writes writes) (not_restrictedFence_acc wait)⟩

end Lachesis.Protocol
