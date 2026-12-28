import Kernels.FA4Backward.Main.ComputeValueCarry
import Kernels.FA4Backward.Accounting

/-! # Eight successive paired products

One witness per chunk keeps the real instruction, its issue position
and its replies. The elected lane can change from one chunk to the next.
The first chunk either starts at zero or reads another bundle's result.
Every later chunk reads its predecessor's entire rank output. -/

namespace Lachesis.Backward.Main.Product
open Front Setup Exec
open FA4Causal (Dots Eight)

set_option maxHeartbeats 1400000
set_option maxRecDepth 8192

variable {S : Launches} {D : Setup S} {H : History S} {j r l c : Nat}

/-- An issued rank, with its position in the runs. -/
structure Issued (D : Setup S) (H : History S) (j : Nat) where
  t : S.Thread
  p : Product t
  n : Nat
  u : Told
  v : Pick
  o : H.E
  active : Active D t
  ready : p.Ready
  seen : Observed H p n j u v o

namespace Issued

variable {x y : Issued D H j}

def initial (x : Issued D H j) (r l : Nat) :=
  if x.p.x.accumulate then (x.u.unit j 3).part 32 (128*r+l) else some 0

def result (x : Issued D H j) (r l : Nat) :=
  bits ((x.p.words j x.u x.v).foldr (fun w s => w+2^32*s) 0) (32*(128*r+l)) 32

theorem write (x : Issued D H j) :
    ∃ w a, H.X.ev w = .unit x.o ⟨outFp x.t j x.p.x,.write .weak a⟩ ∧
      H.X.fp w = outFp x.t j x.p.x ∧
      ∀ r l, (H.X.wv w).part 32 (128*r+l) = some (x.result r l) := by
  obtain ⟨w,event⟩ := x.seen.write
  refine ⟨w,_,event,?_,?_⟩
  · rw [fp_unit event]
    exact out_map x.t j x.p.x
  intro r l
  rw [wv,acc?,event]
  rfl

/-- Exactly the slot and ordering obligations for one carry. -/
structure Follows (x y : Issued D H j) : Prop where
  same : block x.t = block y.t
  rows : x.p.x.m = y.p.x.m
  col : x.p.x.d = y.p.x.d
  enabled : y.p.x.accumulate = true
  edges : ∀ w e a, H.X.ev w = .unit x.o ⟨outFp x.t j x.p.x,.write .weak a⟩ →
    H.X.ev e = .unit y.o ⟨outFp y.t j y.p.x,.read .weak (.feed .acc) (y.u.unit j 3)⟩ →
    ∀ b ∈ outFp y.t j y.p.x, H.X.rf w b e

theorem Follows.link (h : Follows x y) (hr : r < y.p.x.m/2) (hl : l < 128) :
    y.initial r l = some (x.result r l) := by
  obtain ⟨w,a,wr,_,word⟩ := x.write
  obtain ⟨e,rd⟩ := y.seen.loadC h.enabled
  have rf := h.edges w e a wr rd
  rw [sameOutput x.active y.active h.same x.ready.layout y.ready.layout h.rows h.col] at wr
  rw [initial,if_pos h.enabled]
  exact carry y.active y.ready.layout hr hl rd wr rf (word r l)

def Inputs (x : Issued D H j) (r l : Nat) (a b : Nat → Nat) : Prop :=
  (∀ z < 16, (x.u.unit j 0).part 16 (16*r+z) = some (a z)) ∧
  (∀ z < 16, (x.u.unit j (1+l/64)).part 16 (16*(l%64)+z) = some (b z))

theorem eight (xs : Nat → Issued D H j) (a b : Nat → Nat)
    (hr : ∀ i < 8, r < (xs i).p.x.m/2) (hl : l < 128)
    (first : (xs 0).initial r l = some c)
    (step : ∀ i < 7, Follows (xs i) (xs (i+1)))
    (args : ∀ i < 8, (xs i).Inputs r l (fun z => a (16*i+z)) (fun z => b (16*i+z))) :
    Eight a b c ((xs 7).result r l) := by
  let s := fun i => if i = 0 then c else (xs (i-1)).result r l
  refine ⟨s,rfl,rfl,?_⟩
  intro i hi
  have init : (xs i).initial r l = some (s i) := by
    cases i with
    | zero => exact first
    | succ i => exact (step i (by omega)).link (hr _ hi) hl
  obtain ⟨ha,hb⟩ := args i hi
  exact (xs i).ready.dots (hr i hi) hl ha hb init (xs i).v

end Issued
end Lachesis.Backward.Main.Product
#print axioms Lachesis.Backward.Main.Product.Issued.Follows.link
#print axioms Lachesis.Backward.Main.Product.Issued.eight
