import Kernels.FA4Backward.Main.ComputeValueFirst
import Kernels.FA4Backward.Main.ComputeValueSeats
import Kernels.FA4Backward.Main.ComputeValuePhases
import Kernels.FA4Backward.Main.ComputeValueFlushed

/-! # A transfer precedes its own wait and before-fence -/

namespace Lachesis.Backward.Main.Tensor
open Front Setup Exec Load Compute Pulse
open private Compute.through3 from Kernels.FA4Backward.Main.ComputeValuePhases

set_option maxRecDepth 14000
set_option maxHeartbeats 1400000

variable {S : Launches} {D : Setup S} {H : History S} {e : H.E} {t : S.Thread}
  {d i g n k m pc : Nat} {pos : S.Thread → Nat → Nat} {b : Bool}

def Drain (D : Setup S) (t : S.Thread) (n : Nat) (b : Bool) (k : Nat) :=
  (∃ j pc, n < j ∧ j ≤ k ∧ (Main.actions D t)[j]? = some (.tcWait t pc b)) ∧
    (Main.actions D t)[k+1]? = some (fixed tcBefore)

def afterLoad (d g : Nat) := if d = 0 then 0 else 2+g

private theorem finishRead (D : Setup S) (t : S.Thread) (i d g : Nat) (hg : g < 2)
    (normal : ¬(d≠0 ∧ g=1)) :
    ∃ (pre : List Act) (pc : Nat),
      untilGate D t i (afterLoad d g) = pre ++ [.tcWait t pc false,fixed tcBefore] ∧
      readAt D t i d g < (statBook D t).baseAt i + pre.length := by
  by_cases hd : d=0
  · subst d
    refine ⟨a1723 t i ++ a1735 t ++ a1769 D t i ++ Stats.actions t false 0,2196,rfl,?_⟩
    simp [readAt,a1723,a1735,Stats.actions] <;> omega
  obtain rfl : g = 0 := by omega
  refine ⟨probabilities D t i ++ a2375 t i ++ [.tcLoad t 2371 (readCol t 1 0)],2388,?_,?_⟩
  · simp [afterLoad,hd,untilGate]
  simp [readAt,hd,Transfer.dStart,a2375] <;> omega

/-- The upper dP half has no overlap with the dS store. Its wait reaches
the before-fence just before the warp rendezvous at the end of the turn. -/
theorem readDrain (hw : 4 ≤ warp t ∧ warp t < 12) (hi : i < work D t) (hg : g < 2)
    (d : Nat) :
    ∃ k, Drain D t (readAt D t i d g) false k ∧
      k+2 = if d≠0 ∧ g=1 then crossAt D t i d else stage3 D t i (afterLoad d g) := by
  split_ifs
  next late =>
    obtain ⟨hd,rfl⟩ := late
    let pre := probabilities D t i ++ lowActs t i
    refine ⟨flushAt D t i d,⟨⟨(statBook D t).baseAt i+(pre.length+1),2510,?_,?_,?_⟩,
      flush_fence hw hi d⟩,rfl⟩
    · simp [pre,readAt,hd,Transfer.dStart] <;> omega
    · simp [pre,flushAt,beforeFlush,hd,highActs,a2544] <;> omega
    apply (stat_exact D hw).get (show i < (statBook D t).count from hi)
    change (Compute.iteration D t i)[pre.length+1]? = _
    unfold Compute.iteration
    iterate 3 apply Load.Feed.prior_get
    apply Load.Feed.follow_get
    rfl
  next normal =>
    have eqn := finishRead D t i d g hg normal
    obtain ⟨pre,pc,eq,lt⟩ := eqn
    obtain ⟨rest,ha⟩ := Compute.through3 D t i (k:=afterLoad d g) (by unfold afterLoad; split <;> omega)
    rw [eq,List.append_assoc] at ha
    refine ⟨(statBook D t).baseAt i+pre.length,⟨⟨_,pc,lt,le_rfl,?_⟩,?_⟩,?_⟩
    · apply (stat_exact D hw).get (show i < (statBook D t).count from hi)
      change (Compute.iteration D t i)[pre.length]? = _
      rw [ha,List.getElem?_append_right le_rfl,Nat.sub_self]; rfl
    · rw [Nat.add_assoc]
      apply (stat_exact D hw).get (show i < (statBook D t).count from hi)
      change (Compute.iteration D t i)[pre.length+1]? = _
      rw [ha,List.getElem?_append_right (by omega),Nat.add_sub_cancel_left]; rfl
    simp [stage3,eq,Nat.add_assoc]

theorem storeDrain (h : Active D t) (hw : 4 ≤ warp t ∧ warp t < 12)
    (hi : i < work D t) (hg : g < 2) (d : Nat) :
    Drain D t (writeAt D t i d g) true (flushAt D t i d) := by
  refine ⟨⟨_,_,?_,le_rfl,flush_position hw hi d⟩,flush_fence hw hi d⟩
  let p : Producer D := ⟨t,i,g,0,h,hw.1,hw.2,hi,hg,by decide⟩
  exact Nat.add_lt_add_left (Compute.Logged.stores_early p d) _

theorem queryDrain (hw : warp t < 4) (hi : i < work D t) (hk : k < 2) :
    Drain D t ((reduceBook D t).baseAt i+2+k) false ((reduceBook D t).baseAt i + 4) :=
  ⟨⟨_,2974,by omega,le_rfl,(reduce_exact D hw).get (i:=i) (x:=4) hi rfl⟩,
    (reduce_exact D hw).get (i:=i) (x:=5) hi rfl⟩

end Lachesis.Backward.Main.Tensor
#print axioms Lachesis.Backward.Main.Tensor.readDrain
#print axioms Lachesis.Backward.Main.Tensor.storeDrain
