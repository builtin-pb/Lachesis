import Kernels.FA4SplitContext.CorrSharedOrder
import Proofs.Kit.Step

/-! # The same row supplies the normalized vector and the log
After the shared exchange the low bits of a vector column decompose
into a batch, half-batch, word pair and component. -/
namespace Lachesis.FA4SplitContext.Corr.Fix
open Front Flow Prepare Tile
variable {S : Launches} {c : FA4SplitContext.Call} {p f a : Launched}
  {H : History c S p f a} {t u : S.Thread} {B : Block c} {A A' : Nat → Nat → Factors}
  {F F' : Nat → Final} {z z' : Nat → Packed} {i e s : Nat}

theorem Final.log_small {v w : Nat} {G : Final} (log : G.log w v) : v < 2^32 := by
  obtain ⟨_,_,_,_,_,mul,rfl⟩ := log
  have small := AluOp.gives_f32_lt mul
  simp only [AluOp.apply]
  split <;> first | exact small | decide

theorem align (lane : t.2.2.val=logThread i) (dest : u.2.2.val=vecThread i e)
    (cta : t.2.1.val=u.2.1.val) :
    atCell t s (e/8) (e/4%2) (e%4) =
      shared u.2.1.val (pull u.2.2.val s (i/16%8) (e/32)+8*(e/2%2)+4*(e%2)) 4 := by
  obtain ⟨row,high,low⟩ := Block.hits i e
  have v : 2*(e/8)+e/4%2=vecThread i e%8+8*(e/32) := by omega
  unfold atCell pull
  rw [lane,dest,cta,row,v,show (e%4)*4=8*(e/2%2)+4*(e%2) by omega,Nat.add_assoc]

theorem SharedOrder.vector (D : SharedOrder H)
    (ht : t.1.val=1) (hu : u.1.val=1) (cta : t.2.1.val=u.2.1.val)
    (pt : H.Present t) (pu : H.Present u)
    (P : Along 0 (B.trace p f t A F z) (H.runs t))
    (Q : Along 0 (B.trace p f u A' F' z') (H.runs u))
    (lane : t.2.2.val=logThread i) (dest : u.2.2.val=vecThread i e)
    (tile : B.m = i/256) (hi : i<c.nq B.b) (he : e<128) :
    let stage := i/128%2
    (F stage).vector ((F stage).accum (e/8) (e%8))
      ((Block.payload (z' stage) (i/16%8) (e/32) (e/2%2)).field (4*(e%2)) 4) := by
  let a := i/128%2
  have unit : a<2 := Nat.mod_lt _ (by decide)
  have live : B.has u.2.2.val a (i/16%8) := by
    rw [dest]
    exact (B.vec_owner H.contract tile hi he).1
  have bound : e/8<16 := by omega
  have half : e/4%2<2 := by omega
  have pos : e%4<4 := by omega
  have tl : t.2.2.val/128=2 := by rw [lane]; exact (corrLanes i e).1
  have ul : u.2.2.val/128=2 := by rw [dest]; exact (corrLanes i e).2
  obtain ⟨q,b,w,v,lt,arr,store,prod,small⟩ := before_sync pt P unit bound half pos
  obtain ⟨b',q',r,gt,wait,read⟩ :=
    after_sync pu Q unit (j:=i/16%8) (v:=e/32) (d:=e/2%2) (by omega) (by omega) (by omega) live
  have cause := D.cause ht hu tl ul cta unit pt pu lt arr store gt wait read
  have source := D.source ht tl unit bound half pos pt lt arr store read cause
  rw [align lane dest cta] at store
  have equal := transferred (d:=4*(e%2)) (by omega) small store read source
  rw [show 4*(e/4%2)+e%4=e%8 by omega,← equal] at prod
  exact prod

end Lachesis.FA4SplitContext.Corr.Fix

#print axioms Lachesis.FA4SplitContext.Corr.Fix.SharedOrder.vector
