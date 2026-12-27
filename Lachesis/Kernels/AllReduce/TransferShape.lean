import Kernels.AllReduce.Slot.Trace
import Kernels.AllReduce.SharedShape

/-! # Tensor and dynamic shared-memory instructions

The completed graph supplies both accesses of each copy. The registers
used at the two stores can come from separate walks before and after
the warp reduction. -/

namespace Lachesis.AllReduce
open Front

/-- The bytes of instructions outside the tensor and dynamic row sites.
The only other unit is the counter increment. -/
def ancillary {S : Launches} (t : S.Thread) : Loc → Prop
  | .heap a _ => (a < 9 ∨ 14 ≤ a) ∧ a < 22
  | .byte v none b => v = (argument S.launches[t.1]).name ∧ b < 648
  | .byte v (some (c,none)) _ => v = warpName ∧ c = t.2.1.val
  | .bar c _ => c = t.2.1.val
  | .meet c w mask _ => c = t.2.1.val ∧ w = t.2.2.val/32 ∧ mask = full
  | _ => False

def offTensors {S : Launches} (t : S.Thread) (ls : List Location) : Prop :=
  ∀ o v, (o,v) ∈ ls → o = some t.1.val ∧ ancillary t v

/-- The non-object operations outside the transfer sites. Every
poll tests an integer condition defined on every numeric reply. -/
def ordinary {R : Type} {p : Perf} : Op R p → Prop
  | .read _ (.test c) _ | .read _ (.wait c) _ =>
    c.obj = false ∧ ∀ n, (c.eval (.num n)).isSome
  | .read _ .ret _ | .read _ (.feed _) _ | .write .. | .rmw _ (.atom ..) .. => True
  | _ => False

def elementary {S : Launches} (t : S.Thread) (a : Access Location Empty .thread) : Prop :=
  ordinary a.op ∨ (∃ b, a.fp = [(some t.1.val, .bar t.2.1.val b)]) ∨
    ∃ n, a.fp = [(some t.1.val, .meet t.2.1.val (t.2.2.val/32) full n)]

def apartTensors {S : Launches} (t : S.Thread) (r : Record) : Prop :=
  (∀ stage ∈ r.own, ∀ a, Ev.acc a ∈ stage → offTensors t a.fp ∧ elementary t a) ∧
  (∀ unit ∈ r.unit, ∀ a ∈ unit, ordinary a.op ∧ ∀ l ∈ a.fp, ∃ b, l = (some t.1.val,Loc.heap 8 b))

def normTransfer (κ grid saveAt i : ℕ) : Prop :=
  i = entry κ + 33 ∨ i = entry κ + 42 ∨ i = saveAt ∨ i = saveAt+5 ∨ i = saveAt+6 ∨
  i = saveAt+36 ∨ i = grid-66+7 ∨ i = grid-66+65

namespace History
variable {S : Launches} {C : Calls} {H : History S C} (A : H.Control)

structure Control.NormTransfers (t : S.Thread) where
  saveAt : ℕ
  V : ℕ → ℕ
  f : VectorRead
  g : VectorRead
  w : VectorRead
  P : ℕ → ℕ
  R : ℕ → ℕ
  a : Val
  b : Val
  first : Bool
  lo : entry t.1.val + 43 < saveAt
  hi : saveAt + 61 < A.grid t - 66
  start : ∀ {i rc}, (i,rc) ∈ Norm.loadActs (S:=S) t.1 C (t.1.val/16) (t.1.val%8)
    t.2.1.val t.2.2.val (entry t.1.val) (A.first t) first a b → (A.path t).recd i = rc
  save : ∀ {i rc}, (i,rc) ∈ Norm.save t.1.val t.2.1.val t.2.2.val saveAt V → (A.path t).recd i = rc
  rows : ∀ {i rc}, (i,rc) ∈ Norm.rowActs (S:=S) t.1 C (t.1.val/16) (t.1.val%8)
    t.2.1.val t.2.2.val (saveAt+5) f g P → (A.path t).recd i = rc
  wait : (A.path t).recd (saveAt+61) = ⟨[[.asyncWait (.group false 0)]],[]⟩
  out : ∀ {i rc}, (i,rc) ∈ Norm.outActs (S:=S) t.1 C (t.1.val/16) (t.1.val%8)
    t.2.1.val t.2.2.val (A.grid t-66) w R → (A.path t).recd i = rc

variable {A}
structure Transfers (B : Buffers A) where
  full : S.prog.Executes H.runs H.X
  norm : ∀ t : S.Thread, 8 ≤ t.1.val%16 → A.NormTransfers t
  other : ∀ (t : S.Thread) hn i, i < (A.path t).cut →
    ¬normTransfer t.1.val (A.grid t) (norm t hn).saveAt i → apartTensors t ((A.path t).recd i)

end History
end Lachesis.AllReduce
