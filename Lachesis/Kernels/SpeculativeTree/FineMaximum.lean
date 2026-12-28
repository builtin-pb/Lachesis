import Kernels.SpeculativeTree.FineCandidate
import Kernels.SpeculativeTree.FineTotal

/-! # PC 616–660. Put the last positive residual through the crossing
chunk into the same word as the best earlier candidate. -/

namespace Lachesis.SpeculativeTree.Fine
open Front Flow
open CoarseStage (best)
open FinalShared (dynName write)
variable {S : Launches} {n : Nat} {calls : Nat → Batch} {t : S.Thread}
  (H : History S programs n calls)
  {allow : Record → Prop} {T : Track (S.prog.env t) (Follows (S:=S) t.1 allow)}
  {j c : Nat} {x : Batch}

structure MaximumReads (x : Batch) (t : S.Thread) (c : Nat) (allow : Record → Prop) : Prop where
  gather : t.2.2.val = 0 → GatherReads (S:=S) t (warpLatest x t.2.1.val c) allow
  sync : BarAt (S:=S) t (warpMeets t+5) 660 allow

def maximumEvents (x : Batch) (t : S.Thread) (c j : Nat) (d : Told) :=
  (if t.2.2.val = 0 then
    gatherEvents t (warpLatest x t.2.1.val c) (j+1) ++
      [(j+43,write (S:=S) t dynName 2052 (best x t.2.1.val (c+1)))]
   else []) ++ [(j+(totalSteps t-1),Dispatch.barrier (S:=S) t (warpMeets t+5) 660 d)]

include H
set_option maxHeartbeats 650000
set_option maxRecDepth 8192

theorem maximum (ht : t.1.val%3 = 2) (hc : c < 512)
    (ok : MaximumReads (S:=S) x t c allow)
    (p : T.Walk j j 616 (warpMeets t+5) (at616 x t c) []) :
    ∃ d, T.Walk j (j+totalSteps t) 661 (warpMeets t+6) (lastRegs x t)
      (maximumEvents x t c j d) := by
  let u := t.2.2.val
  let b := t.2.1.val
  have h := H.final_text (t:=t) ht
  have hu : u < 1024 := ((H.thread_lt t).2.2 ht).2
  have p := p.branch (w:=ind (u ≠ 0)) h rfl rfl rfl
  simp only [ind_eq,not_not] at p
  by_cases hl : u = 0
  · rw [ite_eq_left hl] at p
    have q := p.keep ((550,warpLatest x b c 0)::lastRegs x t)
      ⟨by rw [←show u/32 = 0 by omega];rfl,rfl,rfl,rfl,rfl,trivial⟩
    have q := q.join (gather_max H ht (latest_fit x b hc) (ok.gather hl) q.resume)
    rw [latest_end] at q
    have q := q.alu (ns:=[u,0]) h rfl rfl rfl rfl rfl (Chunk.nonzero hu)
    have q := q.branch (w:=ind (u ≠ 0)) h rfl rfl rfl
    rw [ind_zero (not_not.mpr hl),ite_eq_left rfl] at q
    have bound : best x b (c+1) < 2^32 := by
      have := prev_le x b (c+1)
      omega
    have q := FinalShared.store q h rfl rfl rfl
      (FinalShared.dynamic H ht (o:=2052) (k:=4) (u:=1) (by decide) (by decide) rfl rfl)
      bound rfl
    obtain ⟨d,q⟩ := barrier q h rfl rfl ok.sync
    refine ⟨d,?_⟩
    simp only [totalSteps,maximumEvents,show t.2.2.val = 0 from hl,↓reduceIte]
    exact q.keep _ ⟨rfl,rfl,rfl,rfl,trivial⟩
  · rw [ite_eq_right hl] at p
    have q := p.alu (ns:=[u,0]) h rfl rfl rfl rfl rfl (Chunk.nonzero hu)
    have q := q.branch (w:=ind (u ≠ 0)) h rfl rfl rfl
    rw [ind_one hl,ite_eq_right (by decide : (1:Nat) ≠ 0)] at q
    obtain ⟨d,q⟩ := barrier q h rfl rfl ok.sync
    refine ⟨d,?_⟩
    simp only [totalSteps,maximumEvents,show t.2.2.val ≠ 0 from hl,↓reduceIte]
    exact q.keep _ ⟨rfl,rfl,rfl,rfl,trivial⟩

end Lachesis.SpeculativeTree.Fine
