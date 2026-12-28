import Kernels.FA4Backward.Main.ComputeStats
import Kernels.FA4Backward.Main.ComputeRead

/-! # The two score-to-probability intervals

Keep the exponentials in full precision for dS, even after writing
their BF16 conversions to Tensor Memory for dV. Both valuations retain
the score operands and the actual LSE responses. -/

namespace Lachesis.Backward.Main.Compute
open Front Setup Script Lachesis.Flow

variable {S : Launches} {D : Setup S} {t u : S.Thread}
  {i n m k : Nat} {f : List Act} {done : List Record → Prop} {log : List Record}
set_option maxRecDepth 24576
set_option maxHeartbeats 2400000

open Final (Piece)
open Segment (word Values)
open Post (rawRegs)

def halfCols (d : Nat) := List.range' d 16
def outValues (d : Nat) (z : State) := (halfCols d).map (word z)

def expCols (d : Nat) := (List.range 16).flatMap fun j => [d+8*j,d+8*j+1]

def r2079 (D : Setup S) (t : S.Thread) (i : Nat) (x : Nat → Nat) : Regs :=
  [(1693,Reduce.address t (writeCol t 0 1)),(1692,Reduce.address t (writeCol t 0 0)),(1684,tid t)] ++
    raw D t i x

def scoreKeys := pairs ++ 1398::frameKeys

def r2087 (D : Setup S) (t : S.Thread) (i : Nat) (x : Nat → Nat) (a : Stats.Reply) : Regs :=
  rawRegs 1694 (Stats.raw false a) 32 ++ r2079 D t i x

def saveA := (1729 :: expCols 1733)

def r2216 (D : Setup S) (t : S.Thread) (i : Nat) (x : Nat → Nat)
    (a : Stats.Reply) (y : State) : Regs :=
  values (halfCols 1855 ++ saveA) (word y) ++ r2087 D t i x a

def r2221 (D : Setup S) (t : S.Thread) (i : Nat) (x : Nat → Nat) (y : State) : Regs :=
  values saveA (word y) ++ r2079 D t i x

def r2229 (D : Setup S) (t : S.Thread) (i : Nat) (x : Nat → Nat)
    (y : State) (b : Stats.Reply) : Regs :=
  rawRegs 1871 (Stats.raw false b) 32 ++ r2221 D t i x y

def r2357 (D : Setup S) (t : S.Thread) (i : Nat) (x : Nat → Nat)
    (y : State) (b : Stats.Reply) (z : State) : Regs :=
  values (halfCols 2031 ++ expCols 1909) (word z) ++ r2229 D t i x y b

def r2358 (D : Setup S) (t : S.Thread) (i : Nat) (y z : State) : Regs :=
  values (expCols 1909) (word z) ++ values (expCols 1733) (word y) ++ (1684,tid t)::rest D t i

variable {x : Nat → Nat} {a b : Stats.Reply} {y z : State}

theorem s2069 (h : Active D t)
    (cont : (script t done).Walk t (round 2) n 2059 m (r2079 D t i x) f log) :
    (script t done).Walk t (round 2) (n+10) 2049 m (raw D t i x) f log := by
  have tx := h.text
  refine Go.alu tx rfl rfl rfl rfl rfl (w:=tid t) rfl ?_
  iterate 7 refine Go.alu tx rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu tx rfl rfl rfl rfl rfl (w:=packed (tid t)) rfl ?_
  refine Go.alu tx rfl rfl rfl rfl rfl (addresses h).2.2.2.1 ?_
  rw [(addresses h).2.2.1]
  exact Go.sel (by trivial) cont

def loadsKeys (d : Nat) := (List.range 32).reverse.map (fun j => d+j)

theorem s2087 (h : Active D t)
    (cont : ∀ y, Knows y (r2087 D t i x a) → Values (S.prog.env t) y 2067 2196 →
      (script t done).Walk t (round 2) n 2196 m (r2216 D t i x a y) f log) :
    (script t done).Walk t (round 2) (n+129) 2067 m (r2087 D t i x a) f log := by
  refine Segment.run h 129 (loadsKeys 1694 ++ 1693::1692::1684::scoreKeys)
    (halfCols 1855 ++ saveA) rfl (by decide +kernel) ?_
  exact cont

theorem s2229 (h : Active D t)
    (cont : ∀ z, Knows z (r2229 D t i x y b) → Values (S.prog.env t) z 2209 2337 →
      (script t done).Walk t (round 2) n 2337 m (r2357 D t i x y b z) f log) :
    (script t done).Walk t (round 2) (n+128) 2209 m (r2229 D t i x y b) f log := by
  refine Segment.run h 128 (loadsKeys 1871 ++ (saveA ++ 1693::1692::1684::scoreKeys))
    (halfCols 2031 ++ expCols 1909) rfl (by decide +kernel) ?_
  exact cont

theorem dropA :
    Keeps (r2216 D t i x a y) (r2221 D t i x y) := by trivial

theorem dropB :
    Keeps (r2357 D t i x y b z) (r2358 D t i y z) := by trivial

end Lachesis.Backward.Main.Compute
#print axioms Lachesis.Backward.Main.Compute.s2087
#print axioms Lachesis.Backward.Main.Compute.s2229
