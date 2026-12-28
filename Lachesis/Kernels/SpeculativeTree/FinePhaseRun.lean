import Kernels.SpeculativeTree.FinePhaseTrace
import Kernels.SpeculativeTree.FineScanLanes
import Kernels.SpeculativeTree.FineScanWarps

/-! # Following a final thread from PC 292 to exit -/

namespace Lachesis.SpeculativeTree.Fine
open Front Flow
open CoarseStage (scaled crossing)

variable {S : Launches} {n : Nat} {calls : Nat → Batch} {t : S.Thread}
  (H : History S programs n calls) (ht : t.1.val%3 = 2)
  {c y : Nat} {p : Plan}

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
include H ht

theorem toScan (hc : crossing (calls (t.1.val/3)) t.2.1.val = some c)
    (hy : y < 2^32) (hs : Float.f32.ex false y = Float.f32.ex false (scaled (calls (t.1.val/3)) t.2.1.val))
    (P : Reached H t p 292 2 (CoarseStage.regs (calls (t.1.val/3)) t)) :
    let x := calls (t.1.val/3)
    ∃ r d, Reached H t (reduced p x t c y r d) 439 9 (at439 x t c y) := by
  intro x
  obtain ⟨T,w,next⟩ := P.next (frontAllow (S:=S) x t c y)
  obtain ⟨r,R⟩ := front H ht hc hy (frontOK H ht (CoarseStage.crossing_lt hc)) w
  rw [zero_add] at R
  obtain ⟨T,w,next⟩ := (next R).next (totalAllow (S:=S) x t c)
  obtain ⟨d,R⟩ := total H ht totalOK w
  rw [zero_add] at R
  obtain ⟨T,w,next⟩ := (next R).next (sumAllow (S:=S) x t c)
  exact ⟨r,d,next (selected_sum H ht sumOK hc hs w)⟩

theorem toCarry (P : Reached H t p 439 9 (at439 (calls (t.1.val/3)) t c y)) :
    let x := calls (t.1.val/3)
    ∃ l w, Reached H t (scanned p x t c l w) 552 (warpMeets t) (at552 x t c y) := by
  intro x
  obtain ⟨T,v,next⟩ := P.next (laneAllow x t c)
  obtain ⟨l,R⟩ := scanLanes H ht laneOK v
  obtain ⟨T,v,next⟩ := (next R).next (warpAllow (S:=S) x t c)
  obtain ⟨w,R⟩ := scanWarps H ht warpOK v
  rw [zero_add] at R
  obtain ⟨T,v,next⟩ := (next R).next (carryAllow (S:=S) x t c)
  exact ⟨l,w,next (scanFinish H ht carryOK v)⟩

theorem toMinimum (hs : Float.f32.ex false y = Float.f32.ex false (scaled (calls (t.1.val/3)) t.2.1.val))
    (P : Reached H t p 552 (warpMeets t) (at552 (calls (t.1.val/3)) t c y)) :
    let x := calls (t.1.val/3)
    ∃ f e, Reached H t (compared p x t c f e) 582 (warpMeets t+2) (at582 x t c y) := by
  intro x
  obtain ⟨T,v,next⟩ := P.next (fun _ => True)
  obtain ⟨f,R⟩ := flags H ht hs (fun _ => trivial) v
  obtain ⟨T,v,next⟩ := (next R).next (edgeAllow (S:=S) x t c)
  obtain ⟨e,R⟩ := edges H ht edgeOK v
  rw [zero_add] at R
  exact ⟨f,e,next R⟩

theorem throughMinimum (hc : c < (calls (t.1.val/3)).chunks)
    (P : Reached H t p 582 (warpMeets t+2) (at582 (calls (t.1.val/3)) t c y)) :
    let x := calls (t.1.val/3)
    ∃ d, Reached H t (proposed p x t c d) 595 (warpMeets t+3) (at595 x t c y) := by
  intro x
  obtain ⟨T,v,next⟩ := P.next (fun _ => True)
  obtain ⟨d,R⟩ := atomics H ht hc (fun _ => trivial) v
  rw [zero_add] at R
  exact ⟨d,next R⟩

theorem throughFallback (hc : crossing (calls (t.1.val/3)) t.2.1.val = some c)
    (hs : Float.f32.ex false y = Float.f32.ex false (scaled (calls (t.1.val/3)) t.2.1.val))
    (P : Reached H t p 595 (warpMeets t+3) (at595 (calls (t.1.val/3)) t c y)) :
    let x := calls (t.1.val/3)
    ∃ d u, Reached H t (fallbackPlan p x t c d u) 661 (lastMeet x t) (lastRegs x t) := by
  intro x
  have hv : x.vocab ≤ 2097152 := (H.inputs t.1).chunks.2.2.2
  have hc' := (CoarseStage.crossing_lt hc).trans_le (H.inputs t.1).width.2.2
  obtain ⟨T,v,next⟩ := P.next (candidateAllow (S:=S) x t c)
  have ok : CandidateReads (S:=S) x t c (candidateAllow (S:=S) x t c) := candidateOK
  have eq : crossing x t.2.1.val = some c := hc
  by_cases hit : index x t.2.1.val = x.vocab
  · obtain ⟨d,R⟩ := candidates H ht hv hc hc' hs hit ok v
    rw [zero_add] at R
    obtain ⟨T,v,next⟩ := (next R).next (maximumAllow (S:=S) x t c)
    obtain ⟨u,R⟩ := maximum H ht hc' maximumOK v
    rw [zero_add] at R
    refine ⟨d,u,?_⟩
    simp only [fallbackPlan,lastMeet,eq,hit,↓reduceIte,reduceCtorEq]
    exact next R
  · obtain ⟨u,R⟩ := found H ht hv hit ok.idx (checkedBar rfl) v
    refine ⟨⟨Told.all,Told.all⟩,u,?_⟩
    simp only [fallbackPlan,lastMeet,eq,hit,↓reduceIte,reduceCtorEq]
    exact next R

private def unused : Detail :=
  let z := Told.all
  let f := fun _ : Nat => z
  ⟨⟨f,z⟩,z,⟨f,z,f,z⟩,⟨f,f,z⟩,z,z,⟨z.own,z⟩,⟨z,z⟩,z⟩

theorem afterCoarse {d : CoarseStage.Trace}
    (hy : y < 2^32) (hs : Float.f32.ex false y = Float.f32.ex false (scaled (calls (t.1.val/3)) t.2.1.val))
    (P : Reached H t (coarsePlan d (calls (t.1.val/3)) t) 292 2
      (CoarseStage.regs (calls (t.1.val/3)) t)) :
    let x := calls (t.1.val/3)
    ∃ e u, Reached H t ((Trace.mk d y e u).plan x t)
      (S.prog.env t).code.length (lastMeet x t+1) [] := by
  intro x
  have stage : ∃ e, Reached H t ((Trace.mk d y e Told.all).beforeExit x t)
      661 (lastMeet x t) (lastRegs x t) := by
    cases hc : crossing x t.2.1.val with
    | none =>
      obtain ⟨T,v,next⟩ := P.next (frontAllow (S:=S) x t 0 y)
      have R := sentinel H ht hc selectedOK v
      refine ⟨unused,?_⟩
      simp only [Trace.beforeExit,hc,lastMeet,↓reduceIte]
      exact next R
    | some c =>
      obtain ⟨r,d',R⟩ := toScan H ht hc hy hs P
      obtain ⟨l,w,R⟩ := toCarry H ht R
      obtain ⟨f,e,R⟩ := toMinimum H ht hs R
      obtain ⟨a,R⟩ := throughMinimum H ht (CoarseStage.crossing_lt hc) R
      obtain ⟨z,u,R⟩ := throughFallback H ht hc hs R
      refine ⟨⟨r,d',l,w,f,e,a,z,u⟩,?_⟩
      simp only [Trace.beforeExit,hc]
      exact R
  obtain ⟨e,R⟩ := stage
  obtain ⟨T,v,next⟩ := R.next (exitAllow x t)
  obtain ⟨u,w⟩ := exit H ht exitOK v
  rw [zero_add] at w
  exact ⟨e,u,next w⟩

end Lachesis.SpeculativeTree.Fine
