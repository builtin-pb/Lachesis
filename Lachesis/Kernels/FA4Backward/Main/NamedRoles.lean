import Kernels.FA4Backward.Main.Route

/-! # The role loops never repeat a cluster or register instruction

Use the warp projections already proved for agreement. It suffices to
check the fixed points of each loop body once. This also isolates the three paired allocator meetings. Data addresses and
which lane is elected have no influence on this property. -/

namespace Lachesis.Backward.Main

open Front Setup Script

set_option maxRecDepth 16384
set_option maxHeartbeats 1800000

variable {S : Launches} {D : Setup S} {t : S.Thread} {i j pc : Nat}

def Forward.ordinaryPC : Point → Bool
  | .broadcast p _ | .check p _ => decide (p ≠ 761 ∧ p ≠ 1595 ∧ p ≠ 1609)

namespace Named

def later : Point → Bool
  | .broadcast .. => true
  | .check p _ => decide (133 < p ∧ p ≠ 1613 ∧ p ≠ 2879)

private def passes (p : Point) := later p && Forward.ordinaryPC p

def Late (f : List Act) : Prop := (f.filterMap point).all passes = true

theorem Late.past {f : List Act} (h : Late f) : (f.filterMap point).all later = true := by
  refine List.all_eq_true.mpr fun x hx => ?_
  exact (Bool.and_eq_true_iff.mp (List.all_eq_true.mp h x hx)).1

theorem Late.ordinary {f : List Act} (h : Late f) :
    (f.filterMap point).all Forward.ordinaryPC = true := by
  refine List.all_eq_true.mpr fun x hx => ?_
  exact (Bool.and_eq_true_iff.mp (List.all_eq_true.mp h x hx)).2

theorem Late.append {f g : List Act} (l : Late f) (r : Late g) : Late (f ++ g) := by
  rw [Late,List.filterMap_append,List.all_append,l,r]; rfl

theorem Late.loop {f : Nat → List Act} (step : ∀ i, Late (f i)) (js : List Nat) :
    Late (js.flatMap f) := by
  induction js with
  | nil => rfl
  | cons j js ih => exact (step j).append ih

end Named

open Named

namespace Reduce

open private strip_points released read_points from Kernels.FA4Backward.Main.ReducePoint in
private theorem late_step (D : Setup S) (t : S.Thread) (i : Nat) : Late (iteration D t i) := by
  refine Late.append ?_ (Late.loop (f:=strip D t i) ?_ (List.range' 0 8))
  · rw [Late,List.filterMap_append,read_points,released]; rfl
  intro j
  rw [Late,strip_points]
  have late : passes (.check (site j+7) 4) ∧ passes (.check (testPC j+1) 0) ∧
      passes (.check (barPC j) 4) := by
    have plain (p y : Nat) (hh : 2879 < p) : passes (.check p y) = true := by
      unfold passes later Forward.ordinaryPC
      apply Bool.and_eq_true_iff.mpr; constructor <;> apply decide_eq_true <;> omega
    refine ⟨plain _ _ ?_,plain _ _ ?_,plain _ _ ?_⟩
    · unfold site; split <;> omega
    · unfold testPC site; split_ifs <;> omega
    · unfold barPC joinPC copyPC testPC site; split_ifs <;> omega
  split <;> simp [late.1,late.2.1,late.2.2]

open private initial_points final_points from Kernels.FA4Backward.Main.Reduce in
theorem late (D : Setup S) (t : S.Thread) : Late (program D t) := by
  refine Late.append ?_ (Late.append (Late.loop (late_step D t) _) ?_)
  · rw [Late,initial_points]; rfl
  rw [Late,final_points]; rfl

end Reduce

namespace Final

open private sync_points finish_points open_points burst_points issue_points from Kernels.FA4Backward.Main.FinalAgree in
theorem late (D : Setup S) (t : S.Thread) : Late (program D t) := by
  simp only [Late,program,path,v0,v1,k0,k1,List.filterMap_append,sync_points,finish_points,open_points,
    burst_points,issue_points]
  split <;> rfl

end Final

namespace Compute

open private entry_points read_points prior_points prob_points notify_points
    returned_points write_points send_points from Kernels.FA4Backward.Main.ComputeAgreeTurn in
private theorem late_step (D : Setup S) (t : S.Thread) (i : Nat) : Late (iteration D t i) := by
  simp only [Late,iteration,probabilities,List.filterMap_append,entry_points,read_points,
    prior_points,prob_points,notify_points,low_points,high_points,returned_points,
    write_points,send_points]
  split <;> rfl

open private start_points from Kernels.FA4Backward.Main.ComputeAgree in
theorem late (D : Setup S) (t : S.Thread) : Late (program D t) := by
  refine Late.append ?_ (Late.append (Late.loop (late_step D t) _) (Final.late D t))
  rw [Late,start_points]; rfl

end Compute

namespace Load

private theorem late_step (D : Setup S) (t : S.Thread) (i : Nat) : Late (step D t i) := by
  simp only [Late,step,List.filterMap_append,skip_poll,skip_fixed,tensor_points,
    expect_points,stats_points]
  rfl

theorem late (D : Setup S) (t : S.Thread) : Late (program D t) := by
  refine Late.append ?_ (Late.append (Late.loop (late_step D t) _) ?_)
  · simp only [Late,start,List.filterMap_append,skip_poll,tensor_points,
      expect_points,stats_points]
    rfl
  simp only [Late,drain,wake,List.filterMap_append,skip_poll,tensor_points,
    expect_points,wake_points,waits_points]
  rfl

end Load

namespace Relay

theorem late (D : Setup S) (t : S.Thread) : Late (program D t) := by
  refine Late.loop (f:=step D t) ?_ _
  intro i
  simp only [Late,step,picked,gate_points,List.filterMap_append,List.filterMap_cons,
    List.filterMap_nil,notifyPeer,giveBack,giveLocal,fixed,Act.poll,Act.signal,
    point,elect,together,ite_self]
  split <;> rfl

end Relay

namespace Issuer
open Chunks Main.Bundle

private theorem late_step (D : Setup S) (t : S.Thread) (i : Nat) : Late (turn D t i) := by
  simp only [Late,turn,a1114,a1208,a1398,waitAt,after,a1117,aK,a1210,a1404,a1280,
    score,kv,report,picked,List.filterMap_append,gate_points,List.filterMap_cons,
    List.filterMap_nil,dq_points,eight_points,Act.poll,Act.commitBoth,fixed,elect,
    together,point,ite_self]
  rfl

private theorem late_products (D : Setup S) (t : S.Thread) : Late (products D t) := by
  have loops : Late (turns D t 0 (more D t)) := Late.loop (late_step D t) _
  have head : Late (warm D t) := by
    simp only [Late,warm,a887,a960,a1026,waitAt,after,score,kv,report,picked,
      List.filterMap_append,gate_points,List.filterMap_cons,List.filterMap_nil,
      eight_points,Act.poll,Act.commitBoth,fixed,elect,together,point,ite_self]
    rfl
  have tail : Late (a1446 D t (more D t)) := by
    simp only [Late,a1446,aK,a1507,waitAt,after,kv,report,picked,
      List.filterMap_append,gate_points,List.filterMap_cons,List.filterMap_nil,
      dq_points,eight_points,Act.poll,Act.commitBoth,fixed,elect,together,point,ite_self]
    rfl
  exact head.append (loops.append tail)

theorem Odd.points (D : Setup S) (t : S.Thread) (pc p i : Nat) (r : Bool) :
    (Odd.report D t pc p i r).filterMap point = [.check (pc+1) 0] := by
  unfold Odd.report picked gate
  cases r <;> split <;> rfl

private theorem Odd.late (D : Setup S) (t : S.Thread) : Late (Odd.program D t) := by
  refine Late.append (Late.append ?_ (Late.loop (f:=Odd.step D t) ?_ _)) ?_
  · simp only [Late,Odd.start,List.filterMap_append,Odd.points]
    rfl
  · intro i
    simp only [Late,Odd.step,List.filterMap_append,Odd.points]
    rfl
  rw [Late,Odd.endTile,Odd.points]
  rfl

theorem leg_late (D : Setup S) (t : S.Thread) : Late (leg D t) := by
  unfold leg
  split
  · exact late_products D t
  exact Odd.late D t

end Issuer

theorem role_late (D : Setup S) (t : S.Thread) : ((role D t).filterMap point).all later = true := by
  unfold role
  split
  · exact (Reduce.late D t).past
  split
  · exact (Compute.late D t).past
  split
  · simp only [Issuer.program,List.filterMap_append,List.all_append,
      (Issuer.leg_late D t).past]
    rfl
  split
  · rw [List.filterMap_append,List.all_append,(Load.late D t).past]; rfl
  split
  · rw [List.filterMap_append,List.all_append,(Relay.late D t).past]; rfl
  rfl

theorem no_return (D : Setup S) (t : S.Thread) (hp : pc ≤ 133 ∨ pc = 1613 ∨ pc = 2879) :
    Point.check pc 0 ∉ (role D t).filterMap point := by
  intro mem
  have passed := List.all_eq_true.mp (role_late D t) _ mem
  simp only [later,decide_eq_true_eq] at passed
  omega

end Lachesis.Backward.Main
#print axioms Lachesis.Backward.Main.no_return
