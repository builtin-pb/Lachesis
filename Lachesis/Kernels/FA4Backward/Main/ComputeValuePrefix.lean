import Kernels.FA4Backward.Main.ComputeValueTags
import Kernels.FA4Backward.Main.ComputeValueSeats
import Kernels.FA4Backward.Main.ComputeAgree

/-! # Phase and meeting ordinals at the two publication points -/

namespace Lachesis.Backward.Main.Compute
open Front Setup Script
open Load (statBook stat_exact)

set_option maxHeartbeats 1400000
set_option maxRecDepth 16384

variable {S : Launches} {D : Setup S} {t u : S.Thread} {i d k : Nat}

theorem take_interval (hw : 4 ≤ warp t ∧ warp t < 12) (hi : i < work D t)
    {f : List Act} (inside : ∃ rest, iteration D t i = f ++ rest) :
    (Main.actions D t).take ((statBook D t).baseAt i + f.length) =
      (statBook D t).pre ++ (statBook D t).page i ++ f := by
  let b := statBook D t
  obtain ⟨ys,hy⟩ := stat_exact D hw
  have bound : i < b.count := hi
  have eq : b.page b.count = b.page i ++ b.turn i ++
      (List.range' (i+1) (b.count-(i+1))).flatMap b.turn := by
    unfold Load.Book.page
    conv => lhs; rw [show b.count = i+(b.count-(i+1)+1) by omega]
    rw [← List.range'_append_1,Nat.zero_add,List.range'_succ,List.flatMap_append,
      List.flatMap_cons,List.append_assoc]
  obtain ⟨g,hg⟩ := inside
  have step : b.turn i = f ++ g := hg
  change Main.actions D t = b.pre ++ b.page b.count ++ ys at hy
  rw [eq,step] at hy
  have dec : ∃ z, Main.actions D t = (b.pre ++ b.page i ++ f) ++ z := by
    refine ⟨g ++ (List.range' (i+1) (b.count-(i+1))).flatMap b.turn ++ ys,?_⟩
    simp only [hy,List.append_assoc]
  obtain ⟨z,hz⟩ := dec
  have len : (statBook D t).baseAt i + f.length = (b.pre ++ b.page i ++ f).length := by
    rw [List.length_append,List.length_append]; rfl
  rw [hz,len,List.take_left] <;> rfl

def toGate (D : Setup S) (t : S.Thread) (i : Nat) :=
  beforeFlush D t i 0 ++ [.tcWait t 2338 true,fixed tcBefore]

def toWarp (D : Setup S) (t : S.Thread) (i : Nat) :=
  beforeFlush D t i 1 ++ [.tcWait t 2674 true,fixed tcBefore]

theorem take_gate (hw : 4 ≤ warp t ∧ warp t < 12) (hi : i < work D t) :
    (Main.actions D t).take (crossAt D t i 0) =
      (statBook D t).pre ++ (statBook D t).page i ++ toGate D t i := by
  have len : crossAt D t i 0 = (statBook D t).baseAt i + (toGate D t i).length := by
    rw [toGate,List.length_append,← Nat.add_assoc]; rfl
  rw [len]
  apply take_interval hw hi
  refine ⟨[.barrier t 2340 3 256 true,fixed tcAfter,fixed tcBefore] ++ signalPair D t 2343 72 ++ releaseRow t 40 ++
    lowActs t i ++ highActs t i ++ returned D t ++ writes t 132096 ++ send t,?_⟩
  simp only [toGate,beforeFlush,iteration,probabilities,notify,a2358,List.append_assoc,↓reduceIte] <;> rfl

theorem take_warp (hw : 4 ≤ warp t ∧ warp t < 12) (hi : i < work D t) :
    (Main.actions D t).take (crossAt D t i 1) =
      (statBook D t).pre ++ (statBook D t).page i ++ toWarp D t i := by
  have len : crossAt D t i 1 = (statBook D t).baseAt i + (toWarp D t i).length := by
    rw [toWarp,List.length_append,← Nat.add_assoc]; rfl
  rw [len]
  apply take_interval hw hi
  refine ⟨[.warpBarrier t 2676,fixed tcAfter,fixed tcBefore] ++ signalPair D t 2679 88 ++
    writes t 132096 ++ send t,?_⟩
  simp only [toWarp,beforeFlush,iteration,returned,a2697,List.append_assoc,
    show (1:Nat) ≠ 0 by decide,↓reduceIte] <;> rfl

open private tag_zero tag_local from Kernels.FA4Backward.Main.ComputeValueTags in
theorem gate_phase (hw : 4 ≤ warp t ∧ warp t < 12) (hi : i < work D t) :
    Named.phase D t 3 (crossAt D t i 0) = 5*i+1 := by
  have len := (List.getElem?_eq_some_iff.mp (cross_gate hw hi)).1
  rw [three_phase D t len.le,take_gate hw hi, List.filterMap_append,List.filterMap_append,
    List.length_append,List.length_append,pre_tags,page_tags]
  have seen : (toGate D t i).filterMap (three t) = [()] := by
    simp only [toGate,beforeFlush,↓reduceIte]
    rw [List.filterMap_append,tagged_scores]
    simp only [List.filterMap_cons,List.filterMap_nil,Act.tcWait,together,fixed,
      tag_zero,tag_local] <;> rfl
  rw [seen,List.length_nil,Nat.zero_add] <;> rfl

open private begin_agree turns_agree from Kernels.FA4Backward.Main.ComputeAgree
open private entry_points read_points prior_points prob_points notify_points
  from Kernels.FA4Backward.Main.ComputeAgreeTurn

theorem same_slot (same : SameWarp t u)
    (hw : 4 ≤ warp t ∧ warp t < 12) (hi : i < work D t) :
    Named.slot D t (crossAt D t i 1) = Named.slot D u (crossAt D u i 1) := by
  have hu : 4 ≤ warp u ∧ warp u < 12 := same.2.2 ▸ hw
  have hj : i < work D u := hi.trans_eq (work_eq D same.2.1)
  rw [Named.slot,Named.slot,take_warp hw hi,take_warp hu hj]
  have turn : ((statBook D t).page i).filterMap point =
      ((statBook D u).page i).filterMap point := turns_agree D same i i rfl
  have pre : ((statBook D t).pre.filterMap point).length =
      ((statBook D u).pre.filterMap point).length := by
    have len (v : S.Thread) : ([firstAction v].filterMap point).length = 1 := rfl
    simp only [statBook,Load.lead,List.filterMap_append,List.length_append,len,
      prologue_agree D same,begin_agree same]
  have rest : ((toWarp D t i).filterMap point).length =
      ((toWarp D u i).filterMap point).length := by
    simp only [toWarp,beforeFlush,show (1:Nat) ≠ 0 by decide,↓reduceIte,probabilities,
      List.filterMap_append,entry_points,read_points,prior_points,prob_points,notify_points,
      low_points,high_points,List.length_append,List.length_cons]
    rfl
  simp only [List.filterMap_append,List.length_append,pre,turn,rest]

end Lachesis.Backward.Main.Compute
#print axioms Lachesis.Backward.Main.Compute.gate_phase
#print axioms Lachesis.Backward.Main.Compute.same_slot
