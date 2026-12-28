import Kernels.FA4Backward.Main.LoadReadGates

/-! # No visits to barriers one and two in the query loop -/

namespace Lachesis.Backward.Main.Final
open Front Setup Script

set_option maxRecDepth 14500
set_option maxHeartbeats 900000

variable {S : Launches} {D : Setup S} {t : S.Thread} {s i j k g n pc : Nat}
    {x : Grad} {f l : List Act} {a : Act}

open Compute

private theorem third (t : S.Thread) (pc : Nat) :
    gateMark t (.barrier t pc 3 256 true) = none := by
  apply gateMark_other
  intro k e
  have eq : 3 = (bid t).val := (Point.check.inj (Option.some.inj e)).2
  simp only [bid,group] at eq
  omega

private theorem load (t : S.Thread) (pc d g : Nat) :
    gateMark t (.tcLoad t pc (readCol t d g)) = none :=
  gateMark_load t pc _ (by unfold readCol; omega)

private theorem store (t : S.Thread) (pc d g : Nat) :
    gateMark t (.tcStore t pc (writeCol t d g)) = none := by
  apply gateMark_other
  intro k e
  have eq : Reduce.address t (writeCol t d g) = (bid t).val :=
    (Point.check.inj (Option.some.inj e)).2
  simp only [Reduce.address,FA4Causal.Act.tcAdr,bid,group,writeCol] at eq
  omega

private theorem stats {b : Bool} :
    (Stats.actions t b g).filterMap (gateMark t) = [] := by
  apply List.filterMap_eq_nil_iff.mpr
  intro a ha
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp ha
  exact gateMark_local

private theorem writeback :
    (Compute.writes t g).filterMap (gateMark t) = [] := by
  apply List.filterMap_eq_nil_iff.mpr
  intro a ha
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp ha
  exact gateMark_local

private theorem pre_gate :
    (a1769 D t i).filterMap (gateMark t) = [] := by
  unfold a1769
  apply gateMark_skip
  unfold Compute.prior
  rw [List.filterMap_append]
  have first : (picked D t 1754 [post96 t]).filterMap (gateMark t) = [] := by
    apply gateMark_pick
    rw [List.filterMap_cons,show gateMark t (post96 t) = none from gateMark_local]
    rfl
  simp only [first,List.filterMap_cons,List.filterMap_nil,Act.tcWait,Act.warpBarrier,
    together,fixed,gateMark_zero,gateMark_local,List.append_nil]

private theorem pair :
    (signalPair D t pc g).filterMap (gateMark t) = [] := by
  unfold signalPair
  apply gateMark_pick
  simp only [List.filterMap_cons,List.filterMap_nil,Act.signal,fixed,gateMark_local]

private theorem row :
    (releaseRow t g).filterMap (gateMark t) = [] := by
  unfold releaseRow
  apply gateMark_skip
  simp only [List.filterMap_cons,List.filterMap_nil,Act.signal,gateMark_local]

theorem iteration_no_mark (D : Setup S) (t : S.Thread) (i : Nat) :
    (iteration D t i).filterMap (gateMark t) = [] := by
  have last : (a2654 t).filterMap (gateMark t) = [] := gateMark_skip writeback
  have fifth : (a2505 t).filterMap (gateMark t) = [] := gateMark_skip writeback
  have endGate : (a2740 t).filterMap (gateMark t) = [] := by
    unfold a2740
    apply gateMark_skip
    simp only [a2743,List.filterMap_cons,List.filterMap_nil,Act.signal,copy,fixed,gateMark_local] <;> rfl
  simp only [iteration,probabilities,notify,lowActs,highActs,returned,Compute.send,List.filterMap_append,
    pre_gate,pair,row,a1723,a1735,probActs,a2358,a2375,a2392,a2500,a2544,a2652,reuse,fifth,last,
    a2697,writeback,a2735,endGate,List.filterMap_cons,List.filterMap_nil,load,store,stats,
    third,Act.tcWait,Act.warpBarrier,together,fixed,gateMark_zero,gateMark_local,
    Issuer.after,Issuer.waitAt,ctaWait,Act.poll] <;> rfl

theorem stages_no_mark (D : Setup S) (t : S.Thread) (i : Nat) :
    ((Load.statBook D t).page i).filterMap (gateMark t) = [] := by
  apply List.filterMap_eq_nil_iff.mpr
  intro a ha
  obtain ⟨n,_,mem⟩ := List.mem_flatMap.mp ha
  exact List.filterMap_eq_nil_iff.mp (iteration_no_mark D t n) a mem

end Lachesis.Backward.Main.Final
#print axioms Lachesis.Backward.Main.Final.stages_no_mark
