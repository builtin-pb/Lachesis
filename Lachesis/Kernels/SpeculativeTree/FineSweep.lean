import Kernels.SpeculativeTree.FineReduce
import Kernels.SpeculativeTree.ChunkPublish

/-! # Full warp sums through the barrier at PC 389 -/

namespace Lachesis.SpeculativeTree.Fine
open Front Flow
open Chunk (weights base residual_le)
open FinalShared (dynName read write)
variable {S : Launches} {n : Nat} {calls : Nat → Batch} {t : S.Thread}
  (H : History S programs n calls)
  {allow : Record → Prop} {T : Track (S.prog.env t) (Follows (S:=S) t.1 allow)}
  {j c y : Nat} {x : Batch}

structure ReduceReads (x : Batch) (t : S.Thread) (c : Nat) (allow : Record → Prop) : Prop where
  sent : ∀ k < 5, OffersAt (S:=S) t (2+k) (363+4*k)
    (fun l => subtotal (weights x t.2.1.val) c k (32*(t.2.2.val/32)+l)) allow
  sync : BarAt (S:=S) t 7 389 allow

def warpSum (x : Batch) (b c w : Nat) :=
  balanced (weights x b) 7 (4096*c+128*w)

def shuffles (x : Batch) (t : S.Thread) (c j : Nat) (d : Nat → Told) :=
  (List.range 5).map fun k => (j+4*k,Dispatch.ballot (S:=S) t (2+k) (363+4*k)
    (subtotal (weights x t.2.1.val) c k t.2.2.val) (d k))

def at382 (x : Batch) (t : S.Thread) (c y : Nat) : Regs :=
  (305,subtotal (weights x t.2.1.val) c 5 t.2.2.val)::forScan x t c y

def at390 (x : Batch) (t : S.Thread) (c y : Nat) : Regs :=
  [(309,7184+4*(t.2.2.val/32)),(310,ind (t.2.2.val ≠ 0))] ++ at382 x t c y

def reduceSteps (t : S.Thread) := 26 + Chunk.leaderCost t.2.2.val

def publishWarp (t : S.Thread) (j v : Nat) :=
  if t.2.2.val%32 = 0 then [(j,write (S:=S) t dynName (32+4*(t.2.2.val/32)) v)] else []

structure Reduction where
  sent : Nat → Told
  wait : Told

def Reduction.events (d : Reduction) (x : Batch) (t : S.Thread) (c j : Nat) :=
  shuffles x t c j d.sent ++
  publishWarp t (j+24) (warpSum x t.2.1.val c (t.2.2.val/32)) ++
  [(j+25+Chunk.leaderCost t.2.2.val,Dispatch.barrier (S:=S) t 7 389 d.wait)]

set_option maxRecDepth 4096
set_option maxHeartbeats 800000

theorem sweep (p : T.Walk j j 363 2 (at363 x t c y) [])
    (h : OfText (S.prog.env t) finalText.line 681 0)
    (ok : ReduceReads (S:=S) x t c allow) :
    ∃ d : Nat → Told, T.Walk j (j+19) 382 7 (at382 x t c y) (shuffles x t c j d) := by
  let r := weights x t.2.1.val
  have hr : ∀ z, r z ≤ 0x7f800000 := residual_le _ _ _
  obtain ⟨d0,_,_,p⟩ := reduce p h rfl rfl rfl rfl hr (k:=0) (by decide)
    (ok.sent 0 (by decide)) rfl rfl rfl rfl (by decide)
  have p := p.alu (ns:=[subtotal r c 1 t.2.2.val]) h rfl rfl rfl rfl rfl (a_mov _)
  have p := p.alu (ns:=[2]) h rfl rfl rfl rfl rfl (a_mov _)
  obtain ⟨d1,_,_,p⟩ := reduce p h rfl rfl rfl rfl hr (k:=1) (by decide)
    (ok.sent 1 (by decide)) rfl rfl rfl rfl (by decide)
  have p := p.alu (ns:=[subtotal r c 2 t.2.2.val]) h rfl rfl rfl rfl rfl (a_mov _)
  have p := p.alu (ns:=[4]) h rfl rfl rfl rfl rfl (a_mov _)
  obtain ⟨d2,_,_,p⟩ := reduce p h rfl rfl rfl rfl hr (k:=2) (by decide)
    (ok.sent 2 (by decide)) rfl rfl rfl rfl (by decide)
  have p := p.alu (ns:=[subtotal r c 3 t.2.2.val]) h rfl rfl rfl rfl rfl (a_mov _)
  have p := p.alu (ns:=[8]) h rfl rfl rfl rfl rfl (a_mov _)
  obtain ⟨d3,_,_,p⟩ := reduce p h rfl rfl rfl rfl hr (k:=3) (by decide)
    (ok.sent 3 (by decide)) rfl rfl rfl rfl (by decide)
  have p := p.alu (ns:=[subtotal r c 4 t.2.2.val]) h rfl rfl rfl rfl rfl (a_mov _)
  have p := p.alu (ns:=[16]) h rfl rfl rfl rfl rfl (a_mov _)
  obtain ⟨d4,_,_,p⟩ := reduce p h rfl rfl rfl rfl hr (k:=4) (by decide)
    (ok.sent 4 (by decide)) rfl rfl rfl rfl (by decide)
  have p := p.alu (ns:=[subtotal r c 5 t.2.2.val]) h rfl rfl rfl rfl rfl (a_mov _)
  exact ⟨fun i => [d0,d1,d2,d3,d4].getD i .all,p.keep _ ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩⟩

include H

theorem publish (ht : t.1.val%3 = 2)
    {i pc m flag src v : Nat} {regs : Regs} {rs : List (Nat × Record)}
    (p : T.Walk i j pc m regs rs)
    (hp : Nat.blt (pc+1) 681 = true)
    (hc : finalText.line pc = (some (flag,true),.bra (pc+2)))
    (hc' : finalText.line (pc+1) =
      (none,.st .weak (.sp .shared) 4 (.disp 309 32 32) [.reg src]))
    (hf : regs.lookup flag = some (ind (t.2.2.val%32 ≠ 0)))
    (hs : regs.lookup 309 = some (7184+4*(t.2.2.val/32)))
    (hv : t.2.2.val%32 = 0 → regs.lookup src = some v)
    (bound : v < 2^32) :
    T.Walk i (j+1+Chunk.leaderCost t.2.2.val) (pc+2) m regs (rs ++ publishWarp t (j+1) v) := by
  have h := H.final_text (t:=t) ht
  have q := p.branch h (Nat.blt_eq.mpr (Nat.lt_of_succ_lt (Nat.blt_eq.mp hp))) hc hf
  simp only [ind_eq,not_not] at q
  unfold Chunk.leaderCost publishWarp
  split
  next hl =>
    rw [ite_eq_left hl] at q
    have hu := ((H.thread_lt t).2.2 ht).2
    have had : opd 0 regs (.disp 309 32 32) = some (7184+(32+4*(t.2.2.val/32))) := by
      rw [opd,hs]
      exact congrArg some (ofInt_add (by omega) (by omega))
    have mem : (S.prog.env t).elems (.sp .shared) 4 1 (7184+(32+4*(t.2.2.val/32))) =
        some [FinalShared.bytes t dynName (32+4*(t.2.2.val/32))] :=
      FinalShared.dynamic H ht (o:=32+4*(t.2.2.val/32)) (k:=4) (u:=1)
        (by decide) (by omega) (by omega) rfl
    exact FinalShared.store q h hp hc' had mem bound (hv hl)
  next hn =>
    rw [ite_eq_right hn] at q
    rw [List.append_nil]
    exact q

theorem leaders (ht : t.1.val%3 = 2)
    (p : T.Walk j j 363 2 (at363 x t c y) [])
    (ok : ReduceReads (S:=S) x t c allow) :
    ∃ d : Reduction, T.Walk j (j+reduceSteps t) 390 8 (at390 x t c y) (d.events x t c j) := by
  let u := t.2.2.val
  let b := t.2.1.val
  let v := warpSum x b c (u/32)
  have h := H.final_text (t:=t) ht
  have hu : u < 1024 := ((H.thread_lt t).2.2 ht).2
  obtain ⟨d,p⟩ := sweep p h ok
  have p := p.alu (ns:=[u%32,0]) h rfl rfl rfl rfl rfl (Chunk.nonzero (u:=u%32) (by omega))
  have p := p.alu (ns:=[u,3]) (w:=u/8) h rfl rfl rfl rfl rfl
    (by rw [a_shr_div (P:=8) rfl,Nat.mod_eq_of_lt (by omega)])
  have p := p.alu (ns:=[u/8,124]) h rfl rfl rfl rfl rfl (Chunk.laneSlot hu)
  have p := p.alu (ns:=[7184,4*(u/32)]) (w:=7184+4*(u/32)) h rfl rfl rfl rfl rfl
    (by rw [a_add]; exact Nat.mod_eq_of_lt (by omega))
  have v0 (hl : u%32=0) : subtotal (weights x b) c 5 u = v := by
    rw [subtotal_exact (r:=weights x b) (residual_le _ _ _) c 5 u (by omega),
      show base c u = 4096*c+128*(u/32) by unfold base;omega]
    rfl
  have bnd : v < 2^32 :=
    (Chunk.balanced_le (residual_le _ _ _) _ _).trans_lt (by decide)
  have p := publish H ht p rfl rfl rfl rfl rfl (fun hl => by rw [←v0 hl];rfl) bnd
  have p := p.alu (ns:=[u,0]) h rfl rfl rfl rfl rfl (Chunk.nonzero hu)
  obtain ⟨bar,p⟩ := barrier p h rfl rfl ok.sync
  rw [show j+19+1+1+1+1+1+Chunk.leaderCost u+1+1 = j+reduceSteps t by unfold reduceSteps u;omega,
      show j+19+1+1+1+1+1+Chunk.leaderCost u+1 = j+25+Chunk.leaderCost u by omega] at p
  exact ⟨⟨d,bar⟩,p.keep _ ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩⟩

end Lachesis.SpeculativeTree.Fine
