import Kernels.FA4Backward.Main.ComputeValueChain
import Kernels.FA4Backward.Main.ComputeValueRead

/-! # The addend at the end of an accumulation

A sequence of eight-instruction bundles covers a contributor's
terms, in order. The final event uses the very word chosen for
the last product. Its cell can be read by either a compute lane
or an epilogue lane. -/

namespace Lachesis.Backward.Main.Product.Issued
open Front Setup Exec

set_option maxHeartbeats 1300000
set_option maxRecDepth 8192

variable {S : Launches} {D : Setup S} {H : History S} {j r l k : Nat}

theorem partial_result (xs : Nat → Nat → Issued D H j) (T : Table)
    (y : Cell) (p : Nat) (pos : 0 < depth D.c y)
    (hr : ∀ s < depth D.c y, ∀ i < 8, r < (xs s i).p.x.m/2)
    (hl : l < 128) (first : (xs 0 0).p.x.accumulate = false)
    (step : ∀ s < depth D.c y, ∀ i < 7, Follows (xs s i) (xs s (i+1)))
    (next : ∀ s, s+1 < depth D.c y → Follows (xs s 7) (xs (s+1) 0))
    (args : ∀ s < depth D.c y, ∀ i < 8,
      let x := if y.x = .v then T.prob else T.ds
      let t := fun z => term D.c y p (128*s+(16*i+z))
      (xs s i).Inputs r l (fun z => x y.b (t z).h (t z).i (t z).j)
        (fun z => Backward.operand D.c D.A.ℓ y (t z))) :
    Partial D.c D.A.ℓ T y p ((xs (depth D.c y-1) 7).result r l) := by
  let acc := fun s => if s=0 then 0 else (xs (s-1) 7).result r l
  unfold Partial count
  rw [Nat.mul_div_cancel_left _ (by decide : 0 < 128)]
  refine ⟨acc,rfl,if_neg pos.ne',?_⟩
  intro s hs t
  have start : (xs s 0).initial r l = some (acc s) := by
    cases s with
    | zero => rw [initial,first]; rfl
    | succ s => exact (next s hs).link (hr _ hs 0 (by decide)) hl
  exact eight (xs s) _ _ (hr _ hs) hl start (step _ hs) (args _ hs)

theorem received (x : Issued D H j) {c a b : Nat} {e o : H.E} {v : Val}
    (site : (outFp x.t j x.p.x)[128*r+l]? = some (some 1,.cell c a b))
    (read : H.X.ev e = .unit o ⟨[(some 1,.cell c a b)],.read .weak (.feed .tmem) v⟩)
    (fromLast : ∀ w z, H.X.ev w = .unit x.o ⟨outFp x.t j x.p.x,.write .weak z⟩ →
      H.X.rf w (some 1,.cell c a b) e) (fallback : Nat) :
    v.loaded 4 fallback % 2^32 = x.result r l := by
  obtain ⟨w,z,wr,fp,word⟩ := x.write
  exact Compute.single_cell D read (fromLast w z wr) (by rw [fp]; exact site)
    (word r l) fallback

end Lachesis.Backward.Main.Product.Issued
#print axioms Lachesis.Backward.Main.Product.Issued.partial_result
#print axioms Lachesis.Backward.Main.Product.Issued.received
