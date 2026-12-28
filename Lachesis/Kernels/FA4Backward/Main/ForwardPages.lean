import Kernels.FA4Backward.Main.ForwardWindow

/-! # Comparing positions within a warp on the road to a release

Warp peers need not have the same program index. They do have the
same number of meetings before starting an interval. Use the actual
intervals of the loader and both sorts of consumers. -/

namespace Lachesis.Backward.Main.Forward
open Front Setup Script Named Load Main.Bundle

set_option maxRecDepth 16384
set_option maxHeartbeats 1450000

variable {S : Launches} {D : Setup S} {t u : S.Thread} {i j n : Nat}
  {b : Bool} {z : Load.Feed}

def meter (f : List Act) (i : Nat) := ((f.take i).filterMap point).length

theorem split_meter (x y : List Act) (n : Nat) :
    meter (x++y) (x.length+n) = (x.filterMap point).length + meter y n := by
  induction x with
  | nil => simp [meter]
  | cons a x ih =>
    rw [List.length_cons,Nat.succ_add]
    unfold meter at *
    cases h : point a <;> simp [h,ih,Nat.add_right_comm]

theorem page (D : Setup S) (t : S.Thread) {B : Book}
    (book : B.Exact (Main.actions D t)) (turn : i < B.count) (ok : j ≤ (B.turn i).length) :
    slot D t (B.baseAt i+j) =
      ((B.pre ++ B.page i).filterMap point).length + meter (B.turn i) j := by
  obtain ⟨ys,eq⟩ := book
  have seq : B.page B.count = B.page i ++ B.turn i ++
      (List.range' (i+1) (B.count-(i+1))).flatMap B.turn := by
    unfold Book.page
    conv => lhs; rw [show B.count = i+(B.count-(i+1)+1) by omega]
    rw [← List.range'_append_1,Nat.zero_add,List.range'_succ,List.flatMap_append,
      List.flatMap_cons,List.append_assoc]
  change meter (Main.actions D t) _ = _
  rw [eq,seq,Book.baseAt,← List.length_append,← List.append_assoc B.pre,
    ← List.append_assoc B.pre,List.append_assoc _ (B.turn i),List.append_assoc,
    List.append_assoc (B.turn i),split_meter]
  unfold meter
  rw [List.take_append_of_le_length ok]

theorem lead_meter (D : Setup S) (sw : SameWarp t u) :
    (lead D t).filterMap point = (lead D u).filterMap point := by
  have same : tid t/128 = tid u/128 := by
    have eq := sw.2.2
    unfold warp at eq
    omega
  simp only [lead,List.filterMap_append,prologue_agree D sw,List.filterMap_cons,
    firstAction,together,point,same]

open private Compute.begin_agree from Kernels.FA4Backward.Main.ComputeAgree in
private theorem pre (D : Setup S) (sw : SameWarp t u) (z : Load.Feed) (b : Bool) :
    (z.book b D t).pre.filterMap point = (z.book b D u).pre.filterMap point := by
  cases b
  · by_cases loc : z.localWord = true
    · exact (by simp only [Load.Feed.book,loc,statBook,Bool.false_eq_true,↓reduceIte,
        List.filterMap_append,lead_meter D sw,Compute.begin_agree sw])
    simp only [Load.Feed.book,loc,Bool.false_eq_true,↓reduceIte,sw.2.1]
    split <;> simp only [mmaBook,oddBook,List.filterMap_append,lead_meter D sw] <;>
      simp only [Issuer.start,List.filterMap_cons,Act.alloc,Alloc.request,base,
        sw.2.1,Act.barrier,point] <;> rfl
  exact lead_meter D sw

private theorem book_turn (D : Setup S) (sw : SameWarp t u) (z : Load.Feed) (b : Bool) (i : Nat) :
    ((z.book b D t).turn i).filterMap point =
      ((z.book b D u).turn i).filterMap point := by
  have eq := work_eq D sw.2.1
  cases b
  · by_cases loc : z.localWord = true
    · simp only [Load.Feed.book,loc,statBook,Bool.false_eq_true,↓reduceIte]
      exact Compute.iteration_agree D sw i
    simp only [Load.Feed.book,loc,Bool.false_eq_true,↓reduceIte,sw.2.1]
    by_cases even : block u%2 = 0
    case neg =>
      simp only [ite_eq_right even,oddBook,eq]
      cases i
      · simp only [Book.sandwich,Issuer.Odd.start,List.filterMap_append,Issuer.Odd.points]
      rw [Book.sandwich,Book.sandwich]
      split <;> simp only [Issuer.Odd.step,Issuer.Odd.endTile,List.filterMap_append,Issuer.Odd.points]
    simp only [ite_eq_left even,mmaBook,eq]
    cases i
    · simp only [Book.sandwich,Issuer.warm,a887,a960,a1026,Issuer.waitAt,Issuer.after,
        Chunks.score,Chunks.kv,Issuer.report,picked,List.filterMap_append,gate_points,
        List.filterMap_cons,List.filterMap_nil,eight_points,Act.poll,
        Act.commitBoth,fixed,elect,together]
      simp only [point,ite_self]
    rw [Book.sandwich,Book.sandwich]
    split
    · exact Issuer.step_agree D t u _
    simp only [Issuer.a1446,aK,a1507,Issuer.waitAt,Issuer.after,Chunks.kv,
      Issuer.report,picked,List.filterMap_append,gate_points,List.filterMap_cons,List.filterMap_nil,
      dq_points,eight_points,Act.poll,Act.commitBoth,fixed,elect,together]
    simp only [point,ite_self]
  simp only [Load.Feed.book,loadBook,↓reduceIte,eq]
  cases i
  · exact Load.start_agree D sw
  rw [Book.sandwich,Book.sandwich]
  split
  · exact Load.step_agree D sw _
  exact Load.drain_agree D sw _ _

theorem base_meter (D : Setup S) (sw : SameWarp t u) (z : Load.Feed) (b : Bool) (i : Nat) :
    (((z.book b D t).pre ++ (z.book b D t).page i).filterMap point).length =
    (((z.book b D u).pre ++ (z.book b D u).page i).filterMap point).length := by
  have p := Reduce.list_agree (f:=(z.book b D t).turn) (g:=(z.book b D u).turn)
    (book_turn D sw z b) (List.range' 0 i)
  rw [List.filterMap_append,List.filterMap_append,Book.page,Book.page,p,pre D sw]

end Lachesis.Backward.Main.Forward
#print axioms Lachesis.Backward.Main.Forward.base_meter
