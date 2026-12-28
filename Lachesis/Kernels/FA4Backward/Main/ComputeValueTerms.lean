import Kernels.FA4Backward.Main.ComputeValueChain
import Kernels.FA4Backward.Main.ComputeValueSpill

/-! # Matching the factor and activation slots to the gradient terms

Each term has one key, one query, and a query head. The query column
packs four subheads in the low bits. The contributor label for dK/dV
selects which four, while that for dQ selects the 256-key pair. -/

namespace Lachesis.Backward.Main.Product.Issued
open Front Setup
open Compute (Producer element derivative)

set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

variable {S : Launches} {D : Setup S} {H : History S} {y : Cell}
  {j r i s p m : Nat} {T : Table} {u : S.Thread}

/-- The two products KQ and VG use exactly the same pair. -/
theorem score_args (x : Issued D H j) (left right : Buffer) (a : Producer D)
    (he : block x.t%2 = 0) (hj : j < 2) (rank : block a.t = block x.t+j)
    (ha : ∀ z < 16, (x.u.unit j 0).part 16 (16*(tid a.t%128)+z) =
      some (input D.c D.A.ℓ left (Load.batch D x.t) (Load.pack D x.t/2)
        (256*pairX D x.t + 128*j + tid a.t%128) (16*i+z)))
    (hb : ∀ z < 16, (x.u.unit j (1+a.column/64)).part 16 (16*(a.column%64)+z) =
      some (input D.c D.A.ℓ right (Load.batch D x.t) (4*Load.pack D x.t+a.column%4)
        (32*(firstTile D x.t+a.i)+a.column/4) (16*i+z))) :
    let e := element D a.t a.i a.g a.j
    let b := Load.batch D a.t
    x.Inputs (tid a.t%128) a.column
      (fun z => input D.c D.A.ℓ left b (e.h/8) e.j (16*i+z))
      (fun z => input D.c D.A.ℓ right b e.h e.i (16*i+z)) := by
  obtain ⟨batch,point⟩ := a.coordinates x.active he hj rank
  dsimp only
  rw [batch,point]
  refine ⟨?_,hb⟩
  change ∀ z < 16, _ = some (input _ _ _ _ ((4*Load.pack D x.t+a.column%4)/8) _ _)
  rw [show (4*Load.pack D x.t+a.column%4)/8 = Load.pack D x.t/2 by omega]
  exact ha

theorem query_args (x : Issued D H j) (T : Table)
    (hx : y.x = .q) (yb : y.b = Load.batch D x.t) (yh : y.h = 4*Load.pack D x.t+r%4)
    (yi : y.i = 32*(firstTile D x.t+m)+16*j+r/4) (label : p = pairX D x.t)
    (ha : ∀ z < 16, (x.u.unit j 0).part 16 (16*r+z) =
      some (derivative T D x.t m j s (16*i+z) r))
    (hb : ∀ z < 16, (x.u.unit j (1+y.e/64)).part 16 (16*(y.e%64)+z) =
      some (input D.c D.A.ℓ .k (Load.batch D x.t) (Load.pack D x.t/2)
        (256*pairX D x.t+(128*s+16*i+z)) y.e)) :
    let g := if y.x = .v then T.prob else T.ds
    let t := fun z => term D.c y p (128*s+(16*i+z))
    x.Inputs r y.e (fun z => g y.b (t z).h (t z).i (t z).j)
      (fun z => Backward.operand D.c D.A.ℓ y (t z)) := by
  simp only [term,Backward.operand,hx,↓reduceIte,yb,yh,yi,label]
  constructor
  · intro z hz
    rw [ha _ hz,derivative,show (64*j+r)%4 = r%4 by omega,
      show (64*j+r)/4 = 16*j+r/4 by omega]
    congr 2 <;> omega
  intro z hz
  rw [hb _ hz,show (4*Load.pack D x.t+r%4)/8 = Load.pack D x.t/2 by omega,
    Nat.add_assoc (128*s)]

theorem first_key (y : Cell) {j r : Nat} (hj : j < 2) (hr : r < 128)
    (yi : y.i = 256*pairX D u+128*j+r) :
    firstQuery D.c y.i = 32*firstTile D u := by
  unfold firstTile firstQuery
  rw [yi,show (256*pairX D u+128*j+r)/256 = pairX D u by omega,
    show 256*pairX D u/256 = pairX D u by omega]
  omega

theorem key_depth (y : Cell) (hx : y.x ≠ .q) (hj : j < 2) (hr : r < 128)
    (yi : y.i = 256*pairX D u+128*j+r) : depth D.c y = work D u := by
  rw [depth,ite_eq_right hx,first_key y hj hr yi,work,Call.tiles]
  omega

theorem key_args (x : Issued D H j) (T : Table)
    (hx : y.x ≠ .q) (hj : j < 2) (hr : r < 128)
    (yb : y.b = Load.batch D x.t) (yh : y.h = Load.pack D x.t/2)
    (yi : y.i = 256*pairX D x.t+128*j+r) (label : p = Load.pack D x.t%2)
    (ha : ∀ z < 16, (x.u.unit j 0).part 16 (16*r+z) =
      some ((if y.x = .v then T.prob else T.ds) (Load.batch D x.t)
        (4*Load.pack D x.t+(16*i+z)%4) (32*(firstTile D x.t+s)+(16*i+z)/4)
        (256*pairX D x.t+128*j+r)))
    (hb : ∀ z < 16, (x.u.unit j (1+y.e/64)).part 16 (16*(y.e%64)+z) =
      some (input D.c D.A.ℓ (if y.x = .v then .g else .q) (Load.batch D x.t)
        (4*Load.pack D x.t+(16*i+z)%4) (32*(firstTile D x.t+s)+(16*i+z)/4) y.e)) :
    let g := if y.x = .v then T.prob else T.ds
    let t := fun z => term D.c y p (128*s+(16*i+z))
    x.Inputs r y.e (fun z => g y.b (t z).h (t z).i (t z).j)
      (fun z => Backward.operand D.c D.A.ℓ y (t z)) := by
  have coords (z : Nat) : term D.c y p (128*s+(16*i+z)) =
      ⟨4*Load.pack D x.t+(16*i+z)%4,32*(firstTile D x.t+s)+(16*i+z)/4,
        256*pairX D x.t+128*j+r⟩ := by
    rw [term,ite_eq_right hx,yh,label,first_key y hj hr yi,yi]
    congr 1 <;> omega
  constructor
  · intro z hz
    simp only [coords,yb]
    exact ha z hz
  intro z hz
  simp only [coords,Backward.operand,yb]
  cases h : y.x with
  | q => exact (hx h).elim
  | k => simpa only [h,ite_eq_right (by decide : Grad.k ≠ Grad.v)] using hb z hz
  | v => simpa only [h,↓reduceIte] using hb z hz

end Lachesis.Backward.Main.Product.Issued
#print axioms Lachesis.Backward.Main.Product.Issued.score_args
#print axioms Lachesis.Backward.Main.Product.Issued.query_args
#print axioms Lachesis.Backward.Main.Product.Issued.key_args
