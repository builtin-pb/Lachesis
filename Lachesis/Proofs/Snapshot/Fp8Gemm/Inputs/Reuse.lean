import Proofs.Snapshot.Fp8Gemm.Inputs.Ledger
import Proofs.Snapshot.Fp8Gemm.Inputs.Rows

/-! # A same-lane wait before each payment and a two-step path back to its own word -/
namespace Lachesis.Gemm.Inputs
open Front Project Flow Scheduler Reader Traffic Prologue Iterations

variable {ℓ : KLaunch} {a b c : Nat} {E : Type}
  {runs : Thread ℓ → List (StepOut Loc)}
  {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {u : Fin ℓ.nctas} {t : Thread ℓ} {r : Fin 4}
  {n i k : Nat}

  {h : Host ℓ program a b c} {v : View h runs G} {win : Nat → Nat → Fin 32}
  {p : Fin 2} {s : Fin 8} {m : Nat} {e f q : E} {d : Input}

variable {w : Key} {z : Seat}

local notation "B" => ledger v u win

/-- A credit returned to any CTA went through the full-word wait
of the leader that issued the commit. -/
theorem returns_after (pay : (B).Post (.empty r,s) n (.release p) e) :
    (B).Pull G ((B).Ask (.full p,s) (n+1)) e := by
  cases pay.2 with
  | release w src hit _ pos =>
    obtain ⟨q,i,read,stamp,ord⟩ := hit.before pos
    exact .direct (Asked.full w src.cluster src.atRank read stamp) ord

theorem load_after {side : Fin 2} (pay : (B).Post (.full p,s) n (.copy d side) e) :
    (B).Pull G ((B).Ask (.empty (source p d side),s) n) e := by
  cases pay.2 with
  | copy w src hit pos =>
    obtain ⟨q,i,read,stamp,ord⟩ := hit.before pos
    exact .direct (Asked.empty w src.cluster src.atRank read stamp) ord

theorem requests (pay : (B).Post (.full p,s) n z e) :
    ∃ r, Seat.release p ∈ (dues (.empty r)).due ∧ (B).Pull G ((B).Ask (.empty r,s) n) e := by
  cases pay.2 with
  | arm w src hit pos =>
    obtain ⟨q,i,read,stamp,ord⟩ := armWait hit pos
    exact ⟨_,awaited _ .B 1,.direct (Asked.empty w src.cluster src.atRank read stamp) ord⟩
  | copy => exact ⟨_,awaited _ _ _,load_after pay⟩

/-- A pair loads a slot only after it returned it, and returns it only after each rank it returns to has sent it a piece. -/
theorem guard (pay : (B).Post w (n+1) z e) :
    (B).Pull G ((B).Ask w (n+1)) e := by
  rcases w with ⟨p|r,s⟩
  · obtain ⟨r,due,read⟩ := requests pay
    exact .via read (i:=.release p) due fun _ prior => returns_after prior
  cases pay.2 with
  | @release t k _ p _ _ w src hit _ pos =>
    obtain ⟨d,side,rfl⟩ := feeds pay.1
    exact .via (returns_after pay) (i:=.copy d side) (due p d side) fun _ prior => load_after prior

end Lachesis.Gemm.Inputs
