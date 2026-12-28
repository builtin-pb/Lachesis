import Kernels.FA4Backward.Main.ComputeSpill

/-! # Both dS transfers in one compute turn

Both groups read and write tensor memory without a wait for the consumers
of the last tile. The credit for the shared buffers follows both.
There is one local spill and one spill to be copied. -/

namespace Lachesis.Backward.Main.Compute
open Front Setup Script Lachesis.Flow

variable {S : Launches} {D : Setup S} {t u : S.Thread}
  {i n m k : Nat} {f : List Act} {done : List Record → Prop} {log : List Record}
set_option maxRecDepth 24576
set_option maxHeartbeats 2400000


open Final (Piece)
open Segment (Values)
open Reduce (tcRead tcWrite)

structure Delta where
  read : Told
  choice : Pick
  wait : Told
  join : Told
  dot : Stats.Reply
  s : State
  write : Told

def Delta.start (a : Delta) (t : S.Thread) (m pc g : Nat) (l : List Record) :=
  Stats.records t true g a.dot.told 8 ++
    (if g=0 then [tcAfter,joined t (m+2) (pc+19) a.join,tcBefore]
     else [joined t (m+2) (pc+18) a.join]) ++
    sync t (m+1) (pc+17) 0 false a.wait [[.asyncWait (.tc false)]] ::
    tcRead t m pc (readCol t 1 g) a.read :: l

def lowActs (t : S.Thread) (i : Nat) :=
  a2375 t i ++ a2392 t ++ Stats.actions t true 0 ++ a2500 t

def highActs (t : S.Thread) (i : Nat) :=
  a2544 t ++ Stats.actions t true 1 ++ a2652 t ++ reuse t i ++ a2505 t ++ a2654 t

structure Low where
  ready : List Record
  a : Delta

def Low.Valid (r : Low) (D : Setup S) (t : S.Thread) (i : Nat) (y z : State) : Prop :=
  r.ready.length = (a2375 t i).length ∧
  Knows r.a.s (r2420 D t i y z r.a.read r.a.choice r.a.dot) ∧
  Values (S.prog.env t) r.a.s 2400 2480

def Low.records (r : Low) (t : S.Thread) (m : Nat) (l : List Record) :=
  tcWrite t (m+3) 2480 (writeCol t 1 0) r.a.write (products 2187 r.a.s) ::
    r.a.start t m 2371 0 (r.ready.reverse ++ l)

structure High where
  a : Delta
  accept : Told

def High.Valid (r : High) (D : Setup S) (t : S.Thread) (i : Nat) (z s : State) : Prop :=
  Knows r.a.s (r2572 D t i z s r.a.read r.a.choice r.a.dot) ∧
  Values (S.prog.env t) r.a.s 2520 2600

/-- The high half's transfer, the credit, then the half that stays: the low one, `s`, on rank zero. -/
def High.records (r : High) (t : S.Thread) (i m : Nat) (s : State) (l : List Record) :=
  log2654 t r.a.s (log2505 t s (proxy :: pollRecord (sharedBytes (block t) 104 8) .cluster
    (Phase.odd .parity ((i+1)%2)) r.accept ::
      tcWrite t (m+3) 2600 (writeCol t 1 1) r.a.write (products 2359 r.a.s) ::
        r.a.start t m 2493 1 l))

variable {y z s : State}

theorem lowStep (h : Active D t)
    (cont : ∀ r : Low, r.Valid D t i y z →
      (script t done).Walk t (round 2) n 2481 (m+4) (r2532 D t i z r.a.s)
        f (r.records t m log)) :
    (script t done).Walk t (round 2) (n+127) 2354 m (r2358 D t i y z)
      (lowActs t i ++ f) log := by
  simp only [lowActs,List.append_assoc]
  refine Piece.run (n:=n+110) (s2375 h) ?_
  intro ready len _
  refine s2392 (n:=n+89) h ?_
  intro u v w x
  refine Stats.run (n:=n+81) h (by decide) (by decide) Stats.dotA (by decide) rfl 8 le_rfl ?_
  intro j k
  refine s2420 (n:=n+1) (a:=⟨j,k⟩) (u:=u) (v:=v) h ?_
  intro a b c
  refine s2500 (n:=n) h ?_
  intro p
  exact cont ⟨ready,⟨u,v,w,x,⟨j,k⟩,a,p⟩⟩ ⟨len,b,c⟩

theorem highStep (h : Active D t)
    (cont : ∀ r : High, r.Valid D t i z s →
      (script t done).Walk t (round 2) n 2674 (m+4) (r2697 D t i s r.a.s)
        f (r.records t i m s log)) :
    (script t done).Walk t (round 2) (n+193) 2481 m (r2532 D t i z s)
      (highActs t i ++ f) log := by
  simp only [highActs,List.append_assoc]
  refine Piece.run (n:=n+181) (f:=[]) (s2532 h) ?_
  intro l len _
  obtain rfl := List.length_eq_zero_iff.mp len
  refine s2544 (n:=n+162) h ?_
  intro u v w x
  refine Stats.run (n:=n+154) h (by decide) (by decide) Stats.dotB (by decide) rfl 8 le_rfl ?_
  intro j k
  refine s2572 (n:=n+74) (a:=⟨j,k⟩) (u:=u) (v:=v) h ?_
  intro a b c
  refine s2652 (n:=n+73) h ?_
  intro p
  refine reusing (n:=n+70) h ?_
  intro o
  refine s2505 (n:=n+43) h ?_
  refine s2654 (n:=n) h ?_
  exact cont ⟨⟨u,v,w,x,⟨j,k⟩,a,p⟩,o⟩ ⟨b,c⟩

end Lachesis.Backward.Main.Compute
#print axioms Lachesis.Backward.Main.Compute.lowStep
#print axioms Lachesis.Backward.Main.Compute.highStep
