import Kernels.SpeculativeTree.FineFold

/-! # PC 390–438. The repeated chunk sum equals the selected addend. -/

namespace Lachesis.SpeculativeTree.Fine
open Front Flow Lachesis.Float
open Chunk (weights base residual_le)
open FinalShared (dynName read write)
open CoarseStage (pref scaled crossing)

variable {S : Launches} {n : Nat} {calls : Nat → Batch} {t : S.Thread}
  (H : History S programs n calls)
  {allow : Record → Prop} {T : Track (S.prog.env t) (Follows (S:=S) t.1 allow)}
  {j c y : Nat} {x : Batch}

structure TotalReads (x : Batch) (t : S.Thread) (c : Nat) (allow : Record → Prop) : Prop where
  gather : t.2.2.val = 0 → GatherReads (S:=S) t (warpSum x t.2.1.val c) allow
  sync : BarAt (S:=S) t 8 434 allow

def totalSteps (t : S.Thread) := if t.2.2.val = 0 then 45 else 4

def totalEvents (x : Batch) (t : S.Thread) (c j : Nat) (d : Told) :=
  (if t.2.2.val = 0 then
    gatherEvents t (warpSum x t.2.1.val c) (j+1) ++
      [(j+43,write (S:=S) t dynName 2060 (chunkSum (weights x t.2.1.val) c))]
  else []) ++ [(j+(totalSteps t-1),Dispatch.barrier (S:=S) t 8 434 d)]

def at435 (x : Batch) (t : S.Thread) (c y : Nat) : Regs :=
  (309,7184+4*(t.2.2.val/32))::forScan x t c y

def TotalWord (x : Batch) (t : S.Thread) (c : Nat) (allow : Record → Prop) : Prop :=
  ∀ v, allow (read (S:=S) t dynName 2060 v) ↔ v = .num (chunkSum (weights x t.2.1.val) c)

def totalRead (x : Batch) (t : S.Thread) (c j : Nat) :=
  [(j,read (S:=S) t dynName 2060 (.num (chunkSum (weights x t.2.1.val) c)))]

theorem crossed {b : Nat} (hc : crossing x b = some c)
    (hy : f32.ex false y = f32.ex false (scaled x b)) :
    (AluOp.fsetp ⟨true,true,false,true⟩ f32 false 1).apply [pref x b (c+1),y] = 0 := by
  have hh := CoarseStage.threshold hy c
  rw [ite_eq_left (List.find?_some hc)] at hh
  let cmp := (f32.ex false (pref x b (c+1))).cmp (f32.ex false y)
  change (if (⟨false,false,true,false⟩ : Float.Rel).holds cmp then 1 else (0:Nat)) = 1 at hh
  change (if (⟨true,true,false,true⟩ : Float.Rel).holds cmp then 1 else (0:Nat)) = 0
  rcases cmp with _|_|_|_ <;> first | rfl | contradiction

include H
set_option maxHeartbeats 700000
set_option maxRecDepth 8192

theorem total (ht : t.1.val%3 = 2) (ok : TotalReads (S:=S) x t c allow)
    (p : T.Walk j j 390 8 (at390 x t c y) []) :
    ∃ d, T.Walk j (j+totalSteps t) 435 9 (at435 x t c y) (totalEvents x t c j d) := by
  let u := t.2.2.val
  let b := t.2.1.val
  let v := chunkSum (weights x b) c
  have h := H.final_text (t:=t) ht
  have hu : u < 1024 := ((H.thread_lt t).2.2 ht).2
  have p := p.branch (w:=ind (u ≠ 0)) h rfl rfl rfl
  simp only [ind_eq, not_not] at p
  by_cases hl : u = 0
  · rw [ite_eq_left hl] at p
    have v0 : subtotal (weights x b) c 5 u = warpSum x b c 0 := by
      rw [subtotal_exact (r:=weights x b) (residual_le _ _ _) c 5 u (by omega),
        show base c u = 4096*c+128*0 by unfold base;omega]
      rfl
    have q := p.keep (at431 x t c y (warpSum x b c 0)) ⟨by rw [←v0];rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
    have q := q.join (gather_sum H ht (ok.gather hl) q.resume)
    have q := q.alu (ns:=[u,0]) h rfl rfl rfl rfl rfl (Chunk.nonzero hu)
    have q := q.branch (w:=ind (u ≠ 0)) h rfl rfl rfl
    rw [ind_zero (not_not.mpr hl),ite_eq_left rfl] at q
    have q := FinalShared.store q h rfl rfl rfl
      (FinalShared.dynamic H ht (o:=2060) (k:=4) (u:=1)
        (by decide) (by decide) rfl rfl)
      ((Chunk.chunkSum_le x b c).trans_lt (by decide)) rfl
    obtain ⟨d,q⟩ := barrier q h rfl rfl ok.sync
    refine ⟨d,?_⟩
    simp only [totalSteps,totalEvents,show t.2.2.val = 0 from hl,↓reduceIte]
    exact q.keep _ ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  · rw [ite_eq_right hl] at p
    have q := p.alu (ns:=[u,0]) h rfl rfl rfl rfl rfl (Chunk.nonzero hu)
    have q := q.branch (w:=ind (u ≠ 0)) h rfl rfl rfl
    rw [ind_one hl,ite_eq_right (by decide : (1:Nat) ≠ 0)] at q
    obtain ⟨d,q⟩ := barrier q h rfl rfl ok.sync
    refine ⟨d,?_⟩
    simp only [totalSteps,totalEvents,show t.2.2.val ≠ 0 from hl,↓reduceIte]
    exact q.keep _ ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem selected_sum (ht : t.1.val%3 = 2) (ok : TotalWord (S:=S) x t c allow)
    (hc : crossing x t.2.1.val = some c)
    (hy : f32.ex false y = f32.ex false (scaled x t.2.1.val))
    (p : T.Walk j j 435 9 (at435 x t c y) []) :
    T.Walk j (j+4) 439 9 (at439 x t c y) (totalRead x t c j) := by
  let b := t.2.1.val
  have h := H.final_text (t:=t) ht
  have q := FinalShared.load p h rfl rfl rfl
    (FinalShared.dynamic H ht (o:=2060) (k:=4) (u:=1)
      (by decide) (by decide) rfl rfl)
    ((Chunk.chunkSum_le x b c).trans_lt (by decide)) ok
  have q := Chunk.add_step q h rfl rfl rfl (Chunk.sequential_le (Chunk.chunkSum_le x b) c)
    (Chunk.chunkSum_le x b c)
  rw [show fp .add (pref x t.2.1.val c) (chunkSum (weights x b) c) = pref x b (c+1) from
    (sequential_succ (chunkSum (weights x b)) c).symm] at q
  have q := q.alu (ns:=[pref x b (c+1),y]) h rfl rfl rfl rfl rfl (crossed hc hy)
  have q := q.branch (w:=0) h rfl rfl rfl
  exact q.keep _ ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

end Lachesis.SpeculativeTree.Fine
