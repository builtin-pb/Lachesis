import Kernels.FA4SplitContext.SoftOrdinal
import Kernels.FA4SplitContext.CorrReady
import Kernels.MegaMoeEightGpus.Ring2.Induction

/-! # The four named barriers coupled to a correction return word

Fix a CTA and a half of the row tile. Each of its four softmax
warps sends 32 arrivals to a separate 64-seat named barrier. Its
partner correction warp both arrives and waits there. The 128
correction lanes send their releases back to a single mbarrier.
-/

namespace Lachesis.FA4SplitContext.Soft.Link
open Front Exec Ring2
open Dispatch (Location)
variable {c : Call} {S : Launches} {p f a : Launched}

def id (u : Nat) (g : Fin 4) : BarId :=
  ⟨g.val+(if u = 0 then 3 else 7),by split <;> omega⟩

def row (x u : Nat) (g : Fin 4) : Location := (some 1,.bar x (id u g))
def bell (x u : Nat) : List Location := Tile.shared x (208+8*u) 8

def sub (t : S.Thread) : Fin 4 := ⟨t.2.2.val/32%4,Nat.mod_lt _ (by decide)⟩
def seat (t : S.Thread) := t.2.2.val%32 + (if t.2.2.val/128=2 then 32 else 0)

structure Lane (x b : Nat) (t : S.Thread) : Prop where
  launch : t.1.val = 1
  cta : t.2.1.val = x
  group : t.2.2.val/128 = b

def check (v w : Val) : Op Empty .thread :=
  .read (.strong .acquire .cta) (.wait (.past v.phase)) w

def listen (n : Nat) (v : Val) : Op Empty .thread :=
  .read (.strong .acquire .cta) (.wait (.parity (n%2 == 0))) v

def arrives (H : History c S p f a) (x u : Nat) (g : Fin 4) (m p : Nat) (e : H.E) :=
  ∃ t : S.Thread, ∃ i v, (Lane x u t ∨ Lane x 2 t) ∧ sub t=g ∧ seat t=p ∧
    sequence H t 2 [row x u g] i = m ∧ Stage H t i 2 [row x u g] (bar v) e

def accepted (H : History c S p f a) (x u : Nat) (g : Fin 4) (n : Nat) (q : H.E) :=
  ∃ t : S.Thread, ∃ i a v w, Lane x 2 t ∧ sub t=g ∧
    sequence H t 2 [row x u g] i + 1 = n ∧ Stage H t i 2 [row x u g] (bar v) a ∧
    Stage H t i 3 [row x u g] (check v w) q

def returned (H : History c S p f a) (x u m p : Nat) (e : H.E) :=
  ∃ t : S.Thread, ∃ i v, Lane x 2 t ∧ t.2.2.val%128=p ∧
    sequence H t 0 (bell x u) i = m ∧ Stage H t i 0 (bell x u) (update v) e

def resumed (H : History c S p f a) (x u n : Nat) (q : H.E) :=
  ∃ t : S.Thread, ∃ i v, Lane x u t ∧ sequence H t 1 (bell x u) i = n ∧
    Stage H t i 1 (bell x u) (listen n v) q

abbrev Word := Option (Fin 4)

def plan (H : History c S p f a) (x u : Nat) : Ring2.Plan Word H.E where
  mode
    | some _, _ => .bar 64 64
    | none, _ => .ring (List.replicate 128 0) []
  arr
    | some g => arrives H x u g
    | none => returned H x u
  wait
    | some g => accepted H x u g
    | none => resumed H x u

/-- Local program order at a visible slot. Reuse of a named barrier
by a softmax lane follows an acquiring observation of the return word.
A correction lane has its own earlier wait on the named barrier. -/
structure Order (H : History c S p f a) (x u : Nat) : Prop where
  half : u < 2
  soft : ∀ ⦃g m p e⦄, arrives H x u g (m+1) p e → p < 32 →
    ∃ q, resumed H x u (m+1) q ∧ H.X.Before q e
  corr : ∀ ⦃g m p e⦄, arrives H x u g (m+1) p e → 32 ≤ p →
    ∃ q, accepted H x u g (m+1) q ∧ H.X.Before q e
  sent : ∀ ⦃m p e⦄, returned H x u m p e →
    ∃ g : Fin 4, g.val=p/32 ∧ ∃ q, accepted H x u g (m+1) q ∧ H.X.Before q e
  floor : ∀ ⦃m e⦄, resumed H x u (m+2) e →
    ∃ q, resumed H x u (m+1) q ∧ H.X.po q e

end Lachesis.FA4SplitContext.Soft.Link
