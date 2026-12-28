import Kernels.FA4Backward.Main.ComputeProb

/-! # Publishing P

The first store waits for the two score reads, then joins all eight
compute warps. The second reuses the scale from the first interval.
Record the two stores with the exact replies to all sixteen LSE
loads, for use after the ordering argument. -/

namespace Lachesis.Backward.Main.Compute
open Front Setup Script Lachesis.Flow

variable {S : Launches} {D : Setup S} {t u : S.Thread}
  {i n m k : Nat} {f : List Act} {done : List Record → Prop} {log : List Record}
set_option maxRecDepth 24576
set_option maxHeartbeats 2400000

open Reduce (tcWrite)
open Segment (Values)

structure Prob where
  a : Stats.Reply
  y : State
  waited : Told
  joined : Told
  first : Told
  b : Stats.Reply
  z : State
  second : Told

def Prob.Valid (p : Prob) (D : Setup S) (t : S.Thread) (i : Nat) (x : Nat → Nat) : Prop :=
  Knows p.y (r2087 D t i x p.a) ∧ Values (S.prog.env t) p.y 2067 2196 ∧
  Knows p.z (r2229 D t i x p.y p.b) ∧ Values (S.prog.env t) p.z 2209 2337

def joined (t : S.Thread) (m pc : Nat) (u : Told) :=
  sync t m pc 3 false u (counted t 3 256 true u) (ArgOk 3 u.ins)

def probActs (t : S.Thread) : List Act :=
  Stats.actions t false 0 ++
  [.tcWait t 2196 false,fixed tcBefore,.barrier t 2198 3 256 true,fixed tcAfter,
   .tcStore t 2200 (writeCol t 0 0)] ++ Stats.actions t false 1 ++
  [.tcStore t 2337 (writeCol t 0 1)]

def Prob.records (p : Prob) (t : S.Thread) (m : Nat) (log : List Record) :=
  let l := Stats.records t false 0 p.a.told 8 ++ log
  let s := tcWrite t (m+2) 2200 (writeCol t 0 0) p.first (outValues 1855 p.y) ::
    tcAfter :: Compute.joined t (m+1) 2198 p.joined :: tcBefore ::
    sync t m 2196 0 false p.waited [[.asyncWait (.tc false)]] :: l
  tcWrite t (m+3) 2337 (writeCol t 0 1) p.second (outValues 2031 p.z) ::
    (Stats.records t false 1 p.b.told 8 ++ s)

theorem probability (h : Active D t) {x : Nat → Nat}
    (cont : ∀ p : Prob, p.Valid D t i x →
      (script t done).Walk t (round 2) n 2338 (m+4) (r2358 D t i p.y p.z) f
        (p.records t m log)) :
    (script t done).Walk t (round 2) (n+289) 2049 m (raw D t i x)
      (probActs t ++ f) log := by
  simp only [probActs,List.append_assoc,List.cons_append,List.nil_append]
  refine s2069 h ?_
  refine Stats.run (n:=n+271) h (by decide) (by decide) Stats.logA (by decide)
    rfl 8 le_rfl ?_
  intro u v
  let a := Stats.Reply.mk u v
  refine s2087 (n:=n+142) (a:=a) h ?_
  intro y hy eat
  refine h.tcWait rfl rfl ?_
  intro w
  refine plain h rfl rfl ?_
  refine barrier h (bid:=3) (w:=true) rfl rfl rfl ?_
  intro b
  refine plain h rfl rfl ?_
  refine h.tcStore (ws:=outValues 1855 y) rfl rfl rfl rfl rfl
    (write_bound t (by decide) (by decide)) ?_
  intro p
  refine Go.sel (dropA (D:=D) (t:=t) (i:=i) (x:=x) (a:=a) (y:=y)) ?_
  refine Stats.run (n:=n+129) h (by decide) (by decide) Stats.logB (by decide)
    rfl 8 le_rfl ?_
  intro u' v'
  let b' := Stats.Reply.mk u' v'
  refine s2229 (n:=n+1) (b:=b') (y:=y) h ?_
  intro z hz ez
  refine h.tcStore (ws:=outValues 2031 z) rfl rfl rfl rfl rfl
    (write_bound t (by decide) (by decide)) ?_
  intro q
  exact Go.sel (dropB (D:=D) (t:=t) (i:=i) (x:=x) (y:=y) (b:=b') (z:=z))
    (cont ⟨a,y,w,b,p,b',z,q⟩ ⟨hy,eat,hz,ez⟩)

end Lachesis.Backward.Main.Compute
#print axioms Lachesis.Backward.Main.Compute.probability
