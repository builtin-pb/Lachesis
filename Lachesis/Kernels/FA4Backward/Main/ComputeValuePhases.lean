import Kernels.FA4Backward.Main.ComputeValuePrefix

/-! # The five barrier-3 phases per work tile

Indices are lengths of the actual intervening lists, including the
conditional shared stores, the retrospective notification on 96
and all eight load vectors of each statistics half. -/

namespace Lachesis.Backward.Main.Compute
open Front Setup Script
open Load (statBook stat_exact)
open private tag_prior tag_local tag_zero tag_read tag_stats tag_writeback tag_pair
  from Kernels.FA4Backward.Main.ComputeValueTags

set_option maxHeartbeats 1400000
set_option maxRecDepth 16384

variable {S : Launches} {D : Setup S} {t : S.Thread} {i d k pc : Nat}

def untilGate (D : Setup S) (t : S.Thread) (i : Nat) : Nat → List Act
  | 0 => a1723 t i ++ a1735 t ++ a1769 D t i ++ Stats.actions t false 0 ++
      [.tcWait t 2196 false,fixed tcBefore]
  | 1 => toGate D t i
  | 2 => probabilities D t i ++ a2375 t i ++
      [.tcLoad t 2371 (readCol t 1 0),.tcWait t 2388 false,fixed tcBefore]
  | 3 => probabilities D t i ++ lowActs t i ++
      [.tcLoad t 2493 (readCol t 1 1),.tcWait t 2510 false]
  | _ => probabilities D t i ++ lowActs t i ++ highActs t i ++ returned D t ++
      writes t 132096

def stage3 (D : Setup S) (t : S.Thread) (i k : Nat) :=
  (statBook D t).baseAt i + (untilGate D t i k).length

def line3 : Nat → Nat
  | 0 => 2198
  | 1 => 2340
  | 2 => 2390
  | 3 => 2511
  | _ => 2712

private theorem through3 (D : Setup S) (t : S.Thread) (i : Nat) (hk : k < 5) :
    ∃ rest, iteration D t i =
      untilGate D t i k ++ (.barrier t (line3 k) 3 256 true :: rest) := by
  interval_cases k
  · refine ⟨[fixed tcAfter,.tcStore t 2200 (writeCol t 0 0)] ++ Stats.actions t false 1 ++
      [.tcStore t 2337 (writeCol t 0 1)] ++ notify D t ++ lowActs t i ++ highActs t i ++
      returned D t ++ writes t 132096 ++ send t,?_⟩
    simp only [iteration,probabilities,probActs,untilGate,List.append_assoc] <;> rfl
  · refine ⟨[fixed tcAfter,fixed tcBefore] ++ signalPair D t 2343 72 ++ releaseRow t 40 ++ lowActs t i ++ highActs t i ++
      returned D t ++ writes t 132096 ++ send t,?_⟩
    simp only [iteration,probabilities,notify,untilGate,toGate,beforeFlush,List.append_assoc,
      ↓reduceIte] <;> rfl
  · refine ⟨[fixed tcAfter] ++ Stats.actions t true 0 ++ a2500 t ++ highActs t i ++
      returned D t ++ writes t 132096 ++ send t,?_⟩
    simp only [iteration,lowActs,untilGate,List.append_assoc] <;> rfl
  · refine ⟨Stats.actions t true 1 ++ a2652 t ++ reuse t i ++ a2505 t ++ a2654 t ++ returned D t ++
      writes t 132096 ++ send t,?_⟩
    simp only [iteration,highActs,untilGate,List.append_assoc] <;> rfl
  refine ⟨releaseRow t 56 ++ a2740 t,?_⟩
  simp only [iteration,untilGate,send,a2735,List.append_assoc] <;> rfl

theorem stage3_at (hw : 4 ≤ warp t ∧ warp t < 12) (hi : i < work D t) (hk : k < 5) :
    (Main.actions D t)[stage3 D t i k]? = some (.barrier t (line3 k) 3 256 true) := by
  apply (stat_exact D hw).get (show i < (statBook D t).count from hi)
  obtain ⟨rest,eq⟩ := through3 D t i hk
  change (iteration D t i)[(untilGate D t i k).length]? = _
  rw [eq,List.getElem?_append_right le_rfl,Nat.sub_self]; rfl

private theorem tags3 (D : Setup S) (t : S.Thread) (i : Nat) (hk : k < 5) :
    ((untilGate D t i k).filterMap (three t)).length = k := by
  have s : (a1723 t i).filterMap (three t) = [] := by
    simp only [a1723,Issuer.waitAt,ctaWait,Issuer.after,fixed,Act.poll,
      List.filterMap_cons,List.filterMap_nil,tag_local] <;> rfl
  have g : (a2375 t i).filterMap (three t) = [] := by
    simp only [a2375,Issuer.waitAt,ctaWait,Issuer.after,fixed,Act.poll,
      List.filterMap_cons,List.filterMap_nil,tag_local] <;> rfl
  interval_cases k
  · simp only [untilGate,List.filterMap_append,s,a1735,tag_read,tag_prior,tag_stats,
      List.filterMap_cons,List.filterMap_nil,Act.tcWait,together,fixed,tag_zero,tag_local] <;> rfl
  · simp only [untilGate,toGate,beforeFlush,↓reduceIte]
    rw [List.filterMap_append,tagged_scores]
    simp only [List.filterMap_cons,List.filterMap_nil,Act.tcWait,together,fixed,
      tag_zero,tag_local] <;> rfl
  all_goals
    simp only [untilGate,List.filterMap_append,tagged_probs,g,tagged_lo,tagged_hi,
      returned,a2697,tag_pair,tag_writeback,tag_read,List.filterMap_cons,
      List.filterMap_nil,Act.tcWait,Act.warpBarrier,together,fixed,tag_zero,tag_local] <;> rfl

theorem stage3_phase (hw : 4 ≤ warp t ∧ warp t < 12) (hi : i < work D t) (hk : k < 5) :
    Named.phase D t 3 (stage3 D t i k) = 5*i+k := by
  obtain ⟨rest,eq⟩ := through3 D t i hk
  have len := (List.getElem?_eq_some_iff.mp (stage3_at hw hi hk)).1
  rw [three_phase D t len.le,stage3,take_interval hw hi (f:=untilGate D t i k) ⟨_,eq⟩,
    List.filterMap_append,List.filterMap_append,List.length_append,List.length_append,
    pre_tags,page_tags,tags3 D t i hk,List.length_nil,Nat.zero_add]

end Lachesis.Backward.Main.Compute
#print axioms Lachesis.Backward.Main.Compute.stage3_phase
#print axioms Lachesis.Backward.Main.Compute.stage3_at
