import Kernels.FA4Backward.Main.LoadReadCircuit

/-! # Poll positions within each interval

The loader's first Qᵗ poll is in interval 1. Its final two polls
for +312 are in the *same* interval, one before the copy and one
after it. The corresponding full +304 poll is always distinct. -/

namespace Lachesis.Backward.Main.Load.Feed
open Front Setup Exec Main.Bundle

variable {S : Launches} {D : Setup S} {t : S.Thread} {i j : Nat} {z : Feed} {b : Bool}

def pickWidth (D : Setup S) (t : S.Thread) :=
  if lane t = leader D t then 2 else 1

def loading (z : Feed) (w n i : Nat) : Nat :=
  if i = n then
    4+3*w + match z with
      | .q => 0 | .log => 1 | .qt => 2 | .g => 3 | .dot => 4 | .kt => 0
  else if i = 0 then
    match z with
    | .q => 1 | .log => 2+5*w | .g => 3+7*w | .dot => 4+13*w
    | .qt => 0 | .kt => 4+15*w
  else
    match z with
    | .q => 2+2*w | .log => 4+5*w | .g => 6+7*w | .dot => 8+11*w
    | .qt | .kt => 0

def oddSlot (z : Feed) (D : Setup S) (t : S.Thread) (i : Nat) : Nat :=
  let warm := 2*pickWidth D t
  let first := 1+pickWidth D t
  match z with
  | .q => if i = 0 then 0 else first
  | .g => if i = 0 then warm else first + warm
  | .kt => warm + warm
  | _ => 0

def usingTile (z : Feed) (D : Setup S) (t : S.Thread) (i : Nat) : Nat :=
  match z with
  | .q | .log => 0
  | .dot => (Compute.probabilities D t i).length
  | .g => if i = 0 then 3 + (a887 D t).length + (Issuer.report D t 833 64).length +
      (Issuer.report D t 838 8).length
          else (Issuer.a1114 D t (i-1)).length
  | .qt => if i < work D t-1 then
      3 + (a1117 D t).length + (Issuer.report D t 1052 64).length +
        (Issuer.report D t 1057 8).length
    else (Issuer.report D t 1333 112).length
  | .kt => (Issuer.warm D t).length

def slot (z : Feed) (b : Bool) (D : Setup S) (t : S.Thread) (i : Nat) :=
  if b then z.loading (pickWidth D t) (work D t) i
  else if z.localWord ∨ block t%2 = 0 then z.usingTile D t i else z.oddSlot D t i

def pageStart (z : Feed) (b : Bool) (D : Setup S) (t : S.Thread) (i : Nat) :=
  (z.book b D t).baseAt (z.sectionNo (work D t) i)

def pollAt (z : Feed) (b : Bool) (D : Setup S) (t : S.Thread) (i : Nat) :=
  z.pageStart b D t i + z.slot b D t i

def poll (z : Feed) (b : Bool) (t : S.Thread) (i : Nat) :=
  Act.poll (sharedBytes (block t) (z.offset (!b)) 8) (z.testScope b t) (phase b i%2 == 0)

/-- Warp 13 checks its previous full phase before each tensor refill.
Q and G have a final test before +328; Qᵗ starts with a phase-zero test. -/
def Probe (z : Feed) (n i : Nat) : Prop :=
  (z = .qt ∧ i < n) ∨ ((z = .q ∨ z = .g) ∧ 0 < i ∧ i ≤ n)

def probeSlot (z : Feed) (D : Setup S) (t : S.Thread) (i : Nat) :=
  if i = work D t then 2+2*pickWidth D t + (if z = .g then 1 else 0)
  else z.slot true D t i + 1

def probeAt (z : Feed) (D : Setup S) (t : S.Thread) (i : Nat) :=
  z.pageStart true D t i + z.probeSlot D t i

def probe (z : Feed) (t : S.Thread) (i : Nat) :=
  Act.poll (sharedBytes (block t) z.ready 8) .cluster (i%2 == 0)

theorem consume_parity (i : Nat) :
    Phase.odd .parity (i%2) = ((i+1)%2 == 0) := by
  simp only [Phase.odd,Nat.mod_mod]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq]
  omega

theorem produce_parity (i : Nat) :
    Phase.odd .parity ((i+1)%2) = (i%2 == 0) := by
  simp only [Phase.odd,Nat.mod_mod]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq]
  omega

end Lachesis.Backward.Main.Load.Feed
#print axioms Lachesis.Backward.Main.Load.Feed.consume_parity
