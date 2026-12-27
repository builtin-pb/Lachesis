import Kernels.SparseAttention.ShieldEdge
import Kernels.SparseAttention.ShieldLetters

/-! # The scheduler clock checked along every edge

The part of a round depends only on the PC. The parity of the round
changes precisely on the acknowledgment. The table follows both
possible parities, including the initial zero before the first loop. -/

namespace Lachesis.SparseAttention.Shield
open Front Flow

def inRange (p a b : Nat) : Bool := Nat.ble a p && Nat.blt p b

def before (p : Nat) : Bool :=
  Nat.blt p 151 || inRange p 2152 2165 || inRange p 2423 2468 ||
  inRange p 2827 2838 || inRange p 2964 2969 || inRange p 2998 3064

def note (p : Nat) : Bool := [2142,2419,2822,2960,2994,3207].any (Nat.beq p)
def tally (p n : Nat) : Nat := bif note p then n+1 else n

def parity (p n : Nat) : Regs :=
  bif Nat.beq p 150 then [(101,n)] else
  bif inRange p 151 2145 then [(102,bif inRange p 2141 2143 then 1-n else n)] else
  bif inRange p 2162 2423 then [(2504,bif inRange p 2418 2420 then 1-n else n)] else
  bif Nat.beq p 2467 then [(2735,n)] else
  bif inRange p 2468 2827 then [(2736,bif inRange p 2821 2823 then 1-n else n)] else
  bif inRange p 2837 2964 then [(3013,bif inRange p 2959 2961 then 1-n else n)] else
  bif inRange p 2969 2998 then
    (3141,bif Nat.beq p 2994 then 1-n else n)::
      (bif Nat.beq p 2975 then [(3146,1-n)] else
       bif inRange p 2976 2980 then [(3147,1-n)] else [])
  else bif inRange p 3063 3210 then [(3227,bif inRange p 3206 3208 then 1-n else n)] else []

def part (p : Nat) : Nat :=
  bif inRange p 2980 2983 then 1 else
  bif Nat.beq p 2983 then 2 else
  bif inRange p 2984 2986 then 3 else
  bif Nat.beq p 2986 then 4 else
  bif inRange p 2133 2135 || inRange p 2410 2412 || inRange p 2813 2815 ||
    inRange p 2951 2953 || Nat.beq p 2987 || inRange p 3198 3200 then 5 else
  bif inRange p 2135 2143 || inRange p 2412 2420 || inRange p 2815 2823 ||
    inRange p 2953 2961 || inRange p 2988 2995 || inRange p 3200 3208 then 6 else 0

def after (p : Nat) : Nat := match p with
  | 2979 => 1
  | 2982 => 2
  | 2983 => 3
  | 2985 => 4
  | 2132 | 2409 | 2812 | 2950 | 2986 | 3197 => 5
  | 2134 | 2411 | 2814 | 2952 | 2987 | 3199 => 6
  | _ => bif note p then 0 else part p

def parTo (p q n : Nat) (l : Flow.Line) : Bool :=
  (parity q (tally p n % 2)).all fun e =>
    (!(Instr.dsts l.2).any (Nat.beq e.1) && (parity p n).lookup e.1 == some e.2) ||
    match l with
      | (none,.alu o a as) =>
        Nat.beq a e.1 && Nat.beq as.length o.arity &&
        (vals 0 (parity p n) as).any fun ns => (o.unspec ns).isNone && Nat.beq (o.apply ns) e.2
      | _ => false

def voteTo (p q : Nat) : Bool :=
  (!inRange q 2429 2436 || Nat.beq q (p+1)) &&
  (!inRange q 2436 2827 || inRange p 2435 2827)

def clockTest : Test := fun p q l _ _ =>
  voteTo p q && Nat.beq (after p) (part q) &&
  (!before q || (before p && !note p)) && parTo p q 0 l && (before p || parTo p q 1 l)

set_option maxRecDepth 10000
set_option maxHeartbeats 3000000

private theorem clock0 : thousand clockTest 0 = true := by decide +kernel
private theorem clock1 : thousand clockTest 1000 = true := by decide +kernel
private theorem clock2 : thousand clockTest 2000 = true := by decide +kernel
private theorem clock3 : thousand clockTest 3000 = true := by decide +kernel

theorem clock_ok {p : Nat} (hp : 126 ≤ p) (hp' : p < 3212) :
    edges clockTest p (line p) = true :=
  tested clock0 clock1 clock2 clock3 hp hp'

end Lachesis.SparseAttention.Shield
