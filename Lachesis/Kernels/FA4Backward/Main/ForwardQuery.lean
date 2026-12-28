import Kernels.FA4Backward.Main.ForwardEdges
import Kernels.FA4Backward.Main.ForwardGap

/-! # The issue lane must rendezvous between the dS and dQ tests and their commits -/

namespace Lachesis.Backward.Main.Forward
open Front Setup Script Named Load Main.Bundle
open Issuer (a1114 a1208 a1446 turn report)

set_option maxRecDepth 16384
set_option maxHeartbeats 1600000

variable {S : Launches} {D : Setup S} {t u : S.Thread} {i k : Nat}

private theorem splitAtNext {x : List Act} {a b : Act} {y : List Act} :
    x ++ [a] ++ [b] ++ y = x ++ ([a] ++ ([b] ++ y)) := by simp only [List.append_assoc]

private theorem untilLocal (D : Setup S) (t u : S.Thread) (i : Nat) :
    meter (a1208 D t i ++ Issuer.a1398 D t i) (Pulse.steady96 D t+1) <
    meter (a1208 D u i ++ Issuer.a1398 D u i) (Pulse.steady96 D u+1+3) := by
  apply Gap.lt
  unfold a1208
  iterate 4 apply Gap.late
  rw [splitAtNext (y:=a1280 D t 0),splitAtNext (y:=a1280 D u 0)]
  refine Gap.head ?_ ?_ ?_ ?_ Nat.zero_lt_one
  · simp [Pulse.steady96] <;> omega
  · simp [Pulse.steady96] <;> omega
  · simp only [Issuer.waitAt,Issuer.after,a1210,Chunks.score,report,picked,
      List.filterMap_append,gate_points,List.filterMap_cons,List.filterMap_nil,
      eight_points,Act.poll,Act.commitBoth,fixed,elect,together]
    simp only [point,ite_self]
  have lim : 1 ≤ (a1280 D u 0).length := by
    unfold a1280 Chunks.dq
    rw [show List.range 8 = [0,1,2,3,4,5,6,7] from rfl,List.flatMap_cons]
    simp [Chunks.dqIssue,picked,gate]
  simp only [List.length_append,List.length_cons,List.length_nil]
  omega

private theorem edge (sw : SameWarp t u) (hw : Pulse.issuing t) (hi : i+1 < work D t)
    (el : lane u = leader D u) :
    slot D t (Pulse.at352 D t (i+1)) < slot D u (Pulse.sendAt D u 336 i 0) := by
  have steady : i < work D u-1 := by rw [← work_eq D sw.2.1]; omega
  refine mma_across (k:=Pulse.wait96 D u i+4) sw hw hi.le
    (List.getElem?_eq_some_iff.mp (Pulse.dq_polls (D:=D) (t:=t)
      (show i < work D t from by omega)).2.1).1.le ?_ ?_
  · have eq : (a1114 D t i).filterMap point = (a1114 D u i).filterMap point := by
      simp only [a1114,Issuer.waitAt,Issuer.after,a1117,aK,Chunks.score,Chunks.kv,
        report,picked,List.filterMap_append,gate_points,List.filterMap_cons,
        List.filterMap_nil,eight_points,Act.poll,Act.commitBoth,fixed,elect,together]
      simp only [point,ite_self]
    simp only [mmaBook,Book.sandwich,work_eq D sw.2.1,ite_eq_left steady,turn,
      Nat.add_sub_cancel,Pulse.wait96,List.append_assoc,Nat.add_assoc]
    rw [split_meter,split_meter,eq]
    exact Nat.add_lt_add_left (untilLocal D t u i) _
  change _ ≤ (mmaBook D u).baseAt (i+1) + Pulse.send D u 336 i 0
  simp only [Pulse.send,Pulse.wait96,Pulse.steady96,a1208,List.length_append,
    List.length_cons,List.length_nil,Pulse.reportWidth el,ite_eq_left (show i+1 < work D u by omega),ite_eq_left steady]
  omega

theorem remote_edge (sw : SameWarp t u) (hw : Pulse.issuing t) (hi : i+1 < work D t)
    (el : lane u = leader D u) :
    slot D t (Pulse.at352 D t (i+1)) < slot D u (Pulse.sendAt D u 336 i 0) :=
  edge sw hw hi el

theorem local_edge (sw : SameWarp t u) (hw : Pulse.issuing t) (hi : i+1 < work D t)
    (el : lane u = leader D u) :
    slot D t (Pulse.at96 D t (i+1)) < slot D u (Pulse.sendAt D u 336 i 0) := by
  refine lt_of_le_of_lt (slot_mono ?_) (edge sw hw hi el)
  unfold Pulse.at96 Pulse.at352
  exact Nat.add_le_add_left (Nat.le_succ _) _

private theorem steady (sw : SameWarp t u) (hw : Pulse.issuing t) (hi : i+1 < work D t)
    (el : lane u = leader D u) :
    slot D t (Pulse.at152 D t i) < slot D u (Pulse.sendAt D u 144 i 0) := by
  have move : i < work D u-1 := by rw [← work_eq D sw.2.1]; omega
  refine mma_across (k:=4) sw hw hi.le
    (List.getElem?_eq_some_iff.mp (Pulse.dq_polls (D:=D) (t:=t)
      (show i < work D t from by omega)).2.2).1.le ?_ ?_
  · simp only [mmaBook,Book.sandwich,work_eq D sw.2.1,ite_eq_left move,Pulse.wait152]
    exact Nat.zero_lt_one
  change _ ≤ (mmaBook D u).baseAt (i+1) + Pulse.send D u 144 i 0
  simp only [Pulse.send,ite_eq_left (show i+1 < work D u by omega),
    a1208,Pulse.reportWidth el,List.length_append,List.length_cons,List.length_nil]
  omega

private theorem untilTail (D : Setup S) (t u : S.Thread) (i : Nat)
    (long : 1 ≤ (a1507 D u 0).length) :
    meter (a1446 D t i) (Pulse.tail96 D t i+2) <
      meter (a1446 D u i) (Pulse.tail96 D u i+2+3) := by
  apply Gap.lt
  unfold a1446
  iterate 4 apply Gap.late
  rw [splitAtNext (y:=a1507 D t 0),splitAtNext (y:=a1507 D u 0)]
  refine Gap.head ?_ ?_ ?_ ?_ Nat.zero_lt_one
  · simp [Pulse.tail96] <;> omega
  · simp [Pulse.tail96] <;> omega
  · simp only [Issuer.waitAt,Issuer.after,aK,Chunks.kv,report,picked,
      List.filterMap_append,gate_points,List.filterMap_cons,List.filterMap_nil,
      eight_points,Act.poll,Act.commitBoth,fixed,elect,together]
    simp only [point,ite_self]
  simp only [List.length_append,List.length_cons,List.length_nil]
  omega

private theorem final_turn (sw : SameWarp t u) (hw : Pulse.issuing t)
    (hi : i+1 = work D t) (el : lane u = leader D u) :
    slot D t (Pulse.at152 D t i) < slot D u (Pulse.sendAt D u 144 i 0) := by
  have last : work D u-1 = i := by rw [← work_eq D sw.2.1]; omega
  have long : 1 ≤ (a1507 D u 0).length := by
    unfold a1507 Chunks.dq
    rw [show List.range 8 = [0,1,2,3,4,5,6,7] from rfl,List.flatMap_cons]
    simp [Chunks.dqIssue,picked,gate]
  refine mma_across (k:=Pulse.tail96 D u i + 5) sw hw hi.le
    (List.getElem?_eq_some_iff.mp (Pulse.dq_polls (D:=D) (t:=t)
      (show i < work D t from by omega)).2.2).1.le ?_ ?_
  · simp only [mmaBook,Book.sandwich,work_eq D sw.2.1,last,lt_self_iff_false,
      Pulse.wait152,↓reduceIte]
    exact untilTail D t u i long
  change _ ≤ (mmaBook D u).baseAt (i+1) + Pulse.send D u 144 i 0
  simp only [Pulse.send,ite_eq_right (show ¬i+1 < work D u by rw [← work_eq D sw.2.1]; omega),
    Pulse.tail96,a1446,List.length_append,List.length_cons,List.length_nil,Pulse.reportWidth el]
  omega

theorem query_free (sw : SameWarp t u) (hw : Pulse.issuing t) (hi : i < work D t)
    (el : lane u = leader D u) :
    slot D t (Pulse.at152 D t i) < slot D u (Pulse.sendAt D u 144 i 0) := by
  rcases (show i+1 ≤ work D t from hi).lt_or_eq with more|last
  · exact steady sw hw more el
  exact final_turn sw hw last el

end Lachesis.Backward.Main.Forward
#print axioms Lachesis.Backward.Main.Forward.query_free
#print axioms Lachesis.Backward.Main.Forward.local_edge
