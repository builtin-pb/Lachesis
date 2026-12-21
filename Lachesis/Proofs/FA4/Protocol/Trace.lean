import Proofs.FA4.Profile
import Proofs.FA4.Protocol.Records

/-!
# Barrier events at positions of the trace

Queries count completed phases. An update contributes one seat of its own
phase. The path proof excludes a fault at a labelled barrier even on a
proposed stall, so every reached barrier has the site's record.
-/

namespace Lachesis.FA4

open Lachesis.Front

inductive Word
  | mb (b : Nat)
  | bar (id : Nat)
  deriving DecidableEq, Repr

def Site.sends : Site → Option (Word × Nat × Nat)
  | .arrive b m p | .load b m p => some (.mb b, m, p)
  | .commit b m | .expect b m => some (.mb b, m, 0)
  | .bar id _ _ m p => some (.bar id, m, p)
  | _ => none

def Site.returns : Site → Option (Word × Nat)
  | .wait b m => some (.mb b, m)
  | .bar id _ true m _ => some (.bar id, m+1)
  | _ => none

def Site.elected : Site → Bool
  | .commit .. | .expect .. | .load .. => true
  | .arrive b .. => b == 112 || b == 120
  | _ => false

namespace Protocol

variable {ℓ : KLaunch} {runs : Thread ℓ → List (StepOut Loc)} {E : Type}
  (f : Profile ℓ runs) (G : Exec (ids (Thread ℓ) Nat Nat Loc) E)

def Label (t : Thread ℓ) (p : Point) (s : Site) : Prop :=
  siteAt (passes ℓ t.1.val) (keys ℓ) t.2.val (f.wins t) p = some s

structure Trace (d : KDecoded) (f : Profile ℓ runs) : Prop where
  prior : ∀ {t : Thread ℓ} {p a}, role ℓ t.1.val t.2.val (f.wins t) p = some a → f.Prior d t p
  records : ∀ {t i r}, (runs t)[i]? = some r →
    Records t.1.val (role ℓ t.1.val t.2.val (f.wins t) (f.pos t i)) r

/-- The thread event of a record stage. -/
def At (t : Thread ℓ) (p : Point) (k : Nat) (e : E) : Prop :=
  ∃ i x, i < (runs t).length ∧ f.pos t i = p ∧ G.ev e = .own t (t,i) k x

def SendAt (t : Thread ℓ) (p : Point) (s : Site) (a : E) : Prop :=
  match s with
  | .load .. | .commit .. => ∃ i, At f G t p 0 i ∧ G.issueOf a = some i ∧ G.obj a ∧ G.mbUpdate a
  | .bar .. => At f G t p 2 a
  | _ => At f G t p 0 a

def WaitAt (t : Thread ℓ) (p : Point) (s : Site) (q : E) : Prop :=
  At f G t p (match s with | .bar .. => 3 | _ => 1) q

/-- In a stall, an elected effect requires all the warp's earlier parity
waits. This is the progress use of the rendezvous of `elect.sync`. -/
def ElectedPrior (D : E → Prop) : Prop :=
  ∀ {t t' : Thread ℓ} {p p' s b m a}, Label f t p s → s.elected → SendAt f G t p s a → D a →
    t'.1 = t.1 → t'.2.val / 32 = t.2.val / 32 → p' < p → Label f t' p' (.wait b m) →
    ∃ q, WaitAt f G t' p' (.wait b m) q ∧ D q

/-- For the other proofs, a hand-off may be requested from any specific
contributor of an earlier phase, including the signal of a unit. -/
structure Flow (f : Profile ℓ runs) (G : Exec (ids (Thread ℓ) Nat Nat Loc) E) : Prop where
  phase : ∀ {t p s w j seat a}, Label f t p s → s.sends = some (w,j,seat) →
    SendAt f G t p s a → (G.rv a).phase = j
  hand : ∀ {t t' : Thread ℓ} {p p' s s' w j m seat}, Label f t p s → s.returns = some (w,m) →
    f.reached t p → t'.1 = t.1 → Label f t' p' s' → s'.sends = some (w,j,seat) → j < m →
    f.reached t' p' ∧ ∃ a q, SendAt f G t' p' s' a ∧ WaitAt f G t p s q ∧
      G.Before a q ∧ G.Obs a q ∧ G.Sync a q ∧ G.tcgen05 a = false ∧ G.tcgen05 q = false

end Protocol
end Lachesis.FA4
