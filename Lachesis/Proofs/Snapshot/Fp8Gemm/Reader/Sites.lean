import Proofs.Snapshot.Fp8Gemm.Scheduler.Script
import Proofs.Snapshot.Shared.Project.Stretch

/-!
# The three clients of a multicast response

The physical locations are known before any agreement on a tile.
Only the slot and parity, the fields of one reply and the loop decision
participate in this slice. The position of a visit is free to depend
on all other computations.
-/

namespace Lachesis.Gemm.Reader

open Project Flow Scheduler

structure Sites where
  first : Nat
  header : Nat
  probe : Nat
  branch : Nat
  index : Nat
  parity : Nat
  raw : Nat
  ok : Nat
  more : Nat
  clear : List Nat
  tick : List Nat

inductive Client | loader | mma | output
  deriving DecidableEq, Repr, Lean.ToExpr

def sites : Client → Sites
  | .loader => ⟨373,410,545,643,343,344,452,454,528,[404,406,407],[635,638,639,640,641,642]⟩
  | .mma => ⟨810,853,854,1024,716,717,729,731,851,[847,849,850],[877,1014,1015,1021,1022,1023]⟩
  | .output => ⟨1084,1130,1131,1852,949,950,960,962,1623,[1120,1128,1129],
      [1223,1838,1839,1843,1844,1845]⟩

def cursor (s : Sites) (n : Nat) : Values :=
  [(s.index,some (slot n)),(s.parity,some (phase n))]

def before (s : Sites) : Fields :=
  [(s.index,some (.var 1)),(s.parity,some (.var 2))]

def sampled (s : Sites) (n : Nat) (ok : Bool) : Values :=
  (s.ok,some ok.toNat) :: cursor s n

def ready (s : Sites) : Fields :=
  (s.ok,some (.var 3)) :: before s

def args (n : Nat) (ok : Bool) : Valuation
  | 1 => slot n
  | 2 => phase n
  | 3 => ok.toNat
  | _ => 0

def result (s : Sites) (n : Nat) (ok : Bool) : Values :=
  (s.more,some ok.toNat) :: cursor s (n+1)

noncomputable def setup (s : Sites) :=
  Relay.check program.body s.header [s.index,s.parity] s.clear s.first []

noncomputable def finish (s : Sites) :=
  Relay.check program.body s.branch [s.more,s.index,s.parity] s.tick (s.probe+23) (ready s)

/-- The loop decisions use only the low two bits of the visit number
and the status bit returned by this visit. -/
def correct (s : Sites) (ys : Fields) : Bool :=
  (List.range 4).all fun n =>
    [true,false].all fun ok => values (args n ok) ys == result s n ok

theorem correct.holds {s : Sites} {ys : Fields} (h : correct s ys) (n : Nat) (ok : Bool) :
    values (args n ok) ys = result s n ok := by
  have test := List.all_eq_true.mp (List.all_eq_true.mp h (n%4)
    (List.mem_range.mpr (Nat.mod_lt _ (by decide)))) ok (by cases ok <;> simp)
  have input : args (n%4) ok = args n ok := by
    have a : slot (n%4) = slot n := by unfold slot; omega
    have b : phase (n%4) = phase n := by unfold phase; omega
    funext d
    unfold args
    rw [a,b]
  have output : result s (n%4) ok = result s n ok := by
    have a : slot (n%4+1) = slot (n+1) := by unfold slot; omega
    have b : phase (n%4+1) = phase (n+1) := by unfold phase; omega
    rw [result,result,cursor,cursor,a,b]
  rw [input,output] at test
  exact eq_of_beq test

end Lachesis.Gemm.Reader
