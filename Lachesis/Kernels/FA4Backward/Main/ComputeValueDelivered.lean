import Kernels.FA4Backward.Main.ComputeValueTimes
import Kernels.FA4Backward.Main.Delivered

/-! # Strip read-from edges suffice to identify each summand

The shared read sees the store even in the tail of a key tile.
Only in-range cells need an arithmetic conclusion. -/

namespace Lachesis.Backward.Main.Reduction
open Front Setup Script
open Compute.Logged (slot Terminal)

set_option maxHeartbeats 1500000
set_option maxRecDepth 12288

variable {S : Launches} {D : Setup S} {H : History S} {T : Table}
  {C : Compute.Logged D H} {all : S.prog.Executes H.runs H.X}

def StripEdges (D : Setup S) (H : History S) (all : S.prog.Executes H.runs H.X) : Prop :=
  ∀ (t : S.Thread) (y : Cell) q p a k (n : Nat) (u : Told) o r, Strip D t y.x q p a k →
    (H.runs t)[n]? = some (Reduce.bulk D t p a k u) →
    H.X.ev o = .own t (t,n) 0 (.issue .bulkGroup) →
    H.X.ev r = .unit o ⟨sharedBytes (block t) p (4*k),.read .weak (.feed .src) (u.unit 0 0)⟩ →
    ∀ j < k, y.Valid {D.c with keys := D.c.padded .k} → q ∈ labels D.c y →
    Backward.writer D.c y q = block t → accumulator D.c y = a+4*j →
    ∀ s i b e f g v z, Active D s → block s = block t → Times D H s y q i b →
    H.X.ev e = .own s (s,i) 0 (.issue .tcLd) →
    H.X.ev f = .unit e ⟨[(some 1,slot y (block t))],.read .weak (.feed .tmem) v⟩ →
    H.X.ev g = .own s (s,b) 0 (.acc ⟨sharedBytes (block t) (p+4*j) 4,.write .weak z⟩) →
    (∀ l ∈ sharedBytes (block t) (p+4*j) 4, H.X.rf g l r) ∧
    (y.Valid D.c → Terminal D H all y q f)

theorem StripEdges.delivered (edge : StripEdges D H all) (hc : S.prog.Complete H.runs)
    (cf : Confined D.c D.A.ℓ H.X) (products : C.GradientEdges all) (stored : C.Stored T) :
    Delivered D H T := by
  intro t x q p a k n u o r strip run own read j hj
  obtain ⟨y,hx,hy,hq,owner,addr⟩ := strip.cell hj
  subst x
  obtain ⟨s,i,b,e,f,g,v,w,hu,hb,time,iss,load,spill⟩ := strip.timed all hc hy hj addr
  obtain ⟨rf,last⟩ := edge t y q p a k n u o r strip run own read
    j hj hy hq owner addr s i b e f g v _ hu hb time iss load spill
  refine ⟨s,b,g,_,spill,Nat.mod_lt _ (by decide),rf,?_⟩
  intro z hz he _ atAddr
  have same := Layout.accumulator_unique D.inv.sizes (Layout.stored hz) hy he (by
    rw [atAddr,addr]
    unfold Front.Apart
    omega)
  subst z
  exact products.receive hc cf stored strip.1 hz hq owner load (last hz) w

end Lachesis.Backward.Main.Reduction
#print axioms Lachesis.Backward.Main.Reduction.StripEdges.delivered
