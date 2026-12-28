import Kernels.FA4Backward.Main.ComputeValueClassify
import Kernels.FA4Backward.Main.ComputeValueLocal
import Kernels.FA4Backward.Main.LoadReadSelected
import Kernels.FA4Backward.Main.ComputeValuePipe

/-! # Numbering readers and writers of a single tensor cell

Even numbers are twice the issuing lane's MMA ordinal. A load gets
the number of its last contributing product. The packed store takes
the following odd number, as does the consuming A read. Thus an
arbitrary overwrite belongs strictly before or strictly after the
producer/consumer pair unless it is that very producer. -/

namespace Lachesis.Backward.Main.Tensor
open Front Setup Exec Issuer
open Pulse (reduceBook)
open Load (statBook)

set_option maxHeartbeats 1400000
set_option maxRecDepth 16000

variable {S : Launches} {D : Setup S} {H : History S} {t u : S.Thread}
  {pos : S.Thread → Nat → Nat} {i j x d r c k n g z : Nat}
  {a e : H.E} {p : Product t} {slot : Option Nat}

def lastStat (i x : Nat) := if x=0 then scoreAt i 7 else gvAt i 7
def lastFinal (D : Setup S) (t : S.Thread) (x : Grad) :=
  if x=.v then dvAt (work D t-1) 7 else dkAt D t (work D t-1) 7

/-- The issuing lane for both ranks. -/
structure Pairing (D : Setup S) (t : S.Thread) (c : Nat) : Prop extends Selected D t where
  home : block t = c-c%2

theorem Pairing.rank (a : Pairing D t c) : c = block t+c%2 := by rw [a.home]; omega

theorem Pairing.unique (a : Pairing D t c) (b : Pairing D u c) : t = u := by
  have sw : SameWarp t u :=
    ⟨a.active.launch.trans b.active.launch.symm,a.home.trans b.home.symm,a.role.trans b.role.symm⟩
  exact a.active.leader_unique.unique ⟨⟨rfl,rfl,rfl⟩,a.elect⟩ ⟨sw,b.elect⟩

theorem stat_intro (hi : i < work D t) (hx : x < 2) :
    Destination D t (256*x) (lastStat i x) := by
  rcases (show x=0 ∨ x=1 by omega) with rfl|rfl
  · exact Destination.score hi (by decide : 7 < 8)
  exact Destination.gv hi (by decide : 7 < 8)

theorem final_intro (h : Active D t) (w : Grad) :
    Destination D t (if w=.v then 128 else 384) (lastFinal D t w) := by
  have hm : work D t - 1 < work D t := by have := h.tiles.1; omega
  unfold lastFinal
  split
  · exact .value hm (by decide)
  exact .key hm (by decide)

def issueAt (z : Nat) := AsyncOp.mma z (if z=64 then 128 else 256,128) false

theorem Kind.op (h : Kind D t k p slot) : p.x.issue = issueAt p.x.d := by cases h <;> rfl

theorem Kind.clean (h : Kind D t k p slot) : p.Clean := by
  cases h with
  | score | gv => exact Product.clean_score
  | key _ hi | value _ hi => exact Product.clean_kv hi
  | query => exact Product.clean_dq

theorem Kind.atDest (h : Kind D t k p slot) : Destination D t p.x.d k := by
  cases h with
  | score h i => exact .score h i
  | gv h i => exact .gv h i
  | key h i => exact .key h i
  | value h i => exact .value h i
  | query h q i => exact .query h q i

theorem Kind.width (h : Kind D t k p slot) :
    (if p.x.m = 128 then 64 else 128 : Nat) = (if p.x.d = 64 then 64 else 128) := by
  cases h <;> rfl

structure Matrix (D : Setup S) (H : History S) (pos : S.Thread → Nat → Nat)
    (t : S.Thread) (c r d : Nat) (e : H.E) (z k : Nat) : Prop where
  act : Data D H pos c r d e t (site D t k) (issueAt z)
  row : r < 128
  lo : z ≤ d
  hi : d < z + (if z=64 then 64 else 128)
  step : Destination D t z k
  rw : (H.X.Writes e ∧ H.X.operand? e = none) ∨ (H.X.Reads e ∧ H.X.operand? e = some .acc)
  source : ∃ p : Product t, ∃ slot b v, Kind D t k p slot ∧ p.x.d = z ∧
    (H.runs t)[pos t (site D t k)]? = some (p.record b v) ∧
    (H.X.Reads e → p.x.accumulate = true)

structure Put (D : Setup S) (H : History S) (pos : S.Thread → Nat → Nat)
    (t : S.Thread) (c r d : Nat) (e : H.E) (i x g : Nat) : Prop where
  act : Data D H pos c r d e t (writeAt D t i x g) .tcSt
  role : 4 ≤ warp t ∧ warp t < 12
  turn : i < work D t
  axis : x < 2
  half : g < 2
  cta : block t = c
  row : tid t%128 = r
  lo : Compute.writeCol t x g ≤ d
  hi : d < Compute.writeCol t x g+16
  writes : H.X.Writes e
  source : ∃ b pc u ws, (H.runs t)[pos t (writeAt D t i x g)]? =
    some (Reduce.tcWrite t b pc (Compute.writeCol t x g) u ws)

def kvAt (D : Setup S) (t : S.Thread) (i x j : Nat) :=
  if x=0 then dvAt i j else dkAt D t i j

structure Factor (D : Setup S) (H : History S) (pos : S.Thread → Nat → Nat)
    (t : S.Thread) (c r d : Nat) (e : H.E) (i x j : Nat) : Prop where
  act : Data D H pos c r d e t (site D t (kvAt D t i x j)) (issueAt (256*x+128))
  turn : i < work D t
  axis : x < 2
  chunk : j < 8
  row : r < 128
  lo : 256*x + 8*j ≤ d
  hi : d < 256*x + 8*j + 8
  reads : H.X.Reads e
  operand : H.X.operand? e = some .tmem

end Lachesis.Backward.Main.Tensor
#print axioms Lachesis.Backward.Main.Tensor.Pairing.unique
#print axioms Lachesis.Backward.Main.Tensor.Kind.op
