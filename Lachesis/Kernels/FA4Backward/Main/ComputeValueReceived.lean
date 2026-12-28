import Kernels.FA4Backward.Main.ComputeValueResult
import Kernels.FA4Backward.Main.ComputeValueTimes

/-! # Publication to the exact lane forwarding a gradient

The sender of a bulk strip need not be the lane that deposited
the requested word. This proof uses the latter lane's read index. -/

namespace Lachesis.Backward.Main.Reduction
open Front Setup Issuer Pulse
open Compute.Logged (Terminal slot query_result kv_result)

set_option maxHeartbeats 1400000
set_option maxRecDepth 16384

variable {S : Launches} {D : Setup S} {H : History S} {u : S.Thread}
  {pos : S.Thread → Nat → Nat} {P : Exec.Ring.Plan Word H.E}
  {o e : H.E} {n i q : Nat} {v : Val} {y : Cell}

def ResultBorder (D : Setup S) (H : History S) (u : S.Thread) (y : Cell) (q i : Nat) : Prop :=
  ∀ (t : S.Thread) (b : Nat → Nat), Elected D H t b → ∀ j < 2,
    block t+j = writer D.c y q →
    let l : Place := (some 1,slot y (writer D.c y q))
    if y.x = .q then
      let m := y.i/32-firstQuery D.c (256*q)/32
      m < work D t → Border H t (b (site D t (dqAt D t m 1 7))) (.mma 64 (128,128) false) u i l
    else
      Border H t
        (b (site D t (if y.x = .v then dvAt (work D t-1) 7 else dkAt D t (work D t-1) 7)))
        (.mma (if y.x = .v then 128 else 384) (256,128) false) u i l

theorem terminal (path : Evidence D H pos P) (all : S.prog.Executes H.runs H.X)
    (hc : S.prog.Complete H.runs) (hu : Active D u) (hy : y.Valid D.c)
    (owner : writer D.c y q = block u) (times : Times D H u y q i n)
    (own : H.X.ev o = .own u (u,i) 0 (.issue .tcLd))
    (read : H.X.ev e = .unit o
      ⟨[(some 1,slot y (writer D.c y q))],.read .weak (.feed .tmem) v⟩)
    (other : ResultBorder D H u y q i) :
    Terminal D H all y q e := by
  intro t b h j hj rank
  have cta := (rank.trans owner).symm
  have border := other t b h j hj rank
  obtain ⟨log,g,index,time⟩ := times
  dsimp only at border ⊢
  by_cases hx : y.x = .q
  · rw [ite_eq_left hx] at time border ⊢
    obtain ⟨hw,atLoad,_⟩ := time
    intro m hm eq
    subst m
    refine query_result path all h hu hj hm rank hy.2.2.2 hx own read ?_ (border hm)
    rw [atLoad]
    exact Reduce.query_notice path all hc h hu index cta hj hw hm _
  rw [ite_eq_right hx] at time border ⊢
  obtain ⟨lo,hi,atLoad,_⟩ := time
  refine kv_result path all h hu hj (by have := h.active.tiles.1; omega)
    rank hy.2.2.2 hx own read ?_ border
  rw [atLoad]
  exact Final.kv_notice path all hc h hu index cta hj ⟨lo,hi⟩ y.x _

end Lachesis.Backward.Main.Reduction
#print axioms Lachesis.Backward.Main.Reduction.terminal
