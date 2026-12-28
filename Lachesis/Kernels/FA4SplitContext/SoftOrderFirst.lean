import Kernels.FA4SplitContext.MatrixIndexScore
import Kernels.FA4SplitContext.MatrixLeader
import Kernels.FA4SplitContext.CorrOverlayPost
import Kernels.FA4SplitContext.SoftOrderBlocks

/-! # The first writer of every score column

A score commit and a score product reading the accumulator both
require an earlier first product of the same group. On the first
turn the two first products are at offsets six and twenty-four. -/
namespace Lachesis.FA4SplitContext.Soft.Order.Route
open Front Flow Prepare Tile Matrix
open Tile.Loader (NoCopy Quiet)
open Dispatch (Location Record)
variable {S : Launches} {c : FA4SplitContext.Call} {p f : Launched} {t : S.Thread}
  {x u i j k b v n pc off : Nat} {e : Env Reg Location}
  {y : Entry Location} {r : Record}

def Needs (x u : Nat) (y : Entry Location) :=
  Sends x u y ∨ ∃ m r, y.shape m r ∧
    r.own[0]?=some [.issue (.mma (64*u) (128,64) false)] ∧ r.unit.map List.length=[4]

theorem Needs.busy (want : Needs x u y) : ∃ m r, y.shape m r ∧ r.unit≠[] := by
  rcases want with ⟨_,_,h⟩|⟨_,_,h,_,l⟩
  · exact ⟨_,_,h,by simp⟩
  exact ⟨_,_,h,by intro bad;simp [bad] at l⟩

private theorem quiet (silent : NoCopy y) : ¬Needs x u y := by
  intro want
  obtain ⟨_,_,sh,busy⟩ := want.busy
  exact busy (silent sh)

private theorem other_post (ne : off≠96+8*u) : ¬Needs x u (Matrix.signal pc x off) := by
  rintro (⟨_,_,_,eq⟩|⟨_,_,⟨_,rfl⟩,bad,_⟩)
  · have cur := congrArg (fun r : Record => ((r.unit[0]?).bind (·[0]?)).map Access.fp) eq
    change some (shared x (96+8*u) 8) = some (shared x off 8) at cur
    exact ne (Corr.Fix.shared_offset (Option.some.inj cur)).symm
  cases bad

private theorem other_score (ne : v≠u ∨ i=0) :
    ¬Needs x u (Matrix.score pc x v k i) := by
  rintro (⟨_,_,_,_,_,_,bad⟩|⟨_,_,⟨_,_,_,_,rfl⟩,hit,len⟩)
  · cases bad
  change some [(Ev.issue (.mma (64*v) (128,64) false) : Ev Location)] =
      some [.issue (.mma (64*u) (128,64) false)] at hit
  simp at hit
  have zero : i=0 := by omega
  subst i
  change [3]=[4] at len
  contradiction

set_option maxHeartbeats 1300000 in
private theorem early (hu : u<2) (small : i≤Index.q u 0 0)
    (get : (Matrix.visit e e.lane x 0 0 n)[i]?=some y) : ¬Needs x u y := by
  change i ≤ 6 + 18*u at small
  simp only [Matrix.visit,initialScores,nextScores,Matrix.give,Matrix.scores,products,
      List.range'_succ,List.range'_zero,List.flatMap_cons,List.flatMap_nil,only,if_pos rfl,
      List.cons_append,List.nil_append] at get
  interval_cases u
  · change i ≤ 6 at small
    interval_cases i <;> cases Option.some.inj get
    all_goals first | exact quiet NoCopy.wait | exact quiet NoCopy.meeting | exact quiet NoCopy.fence | exact other_score (by decide)
  change i ≤ 24 at small
  interval_cases i <;> cases Option.some.inj get
  all_goals first
    | exact quiet NoCopy.wait
    | exact quiet NoCopy.meeting
    | exact quiet NoCopy.fence
    | exact other_post (by decide)
    | exact other_score (by decide)

theorem before_first (won : lead f t=(S.prog.env t).lane) (hu : u<2)
    (site : (Matrix.working c p f t b)[j]?=some y) (want : Needs t.2.1.val u y) :
    ∃ i<j, ∃ pc, (Matrix.working c p f t b)[i]?=some (Matrix.score pc t.2.1.val u 0 0) := by
  let n := iterations c t.2.1.val b
  let start := Leader.base c p t b
  let block := Matrix.visit (S.prog.env t) (S.prog.env t).lane t.2.1.val 0 0 n
  obtain ⟨pc,get⟩ := Index.q_at (S.prog.env t) t.2.1.val hu (Nat.zero_le n) (by decide : 0<12)
  have large : Index.q u 0 0<block.length := (List.getElem?_eq_some_iff.mp get).1
  unfold lead at won
  rw [Matrix.working,won,List.append_assoc,List.append_assoc] at site
  have later : start≤j := by
    by_contra! small
    rw [List.getElem?_append_left small] at site
    have mem := List.mem_of_getElem? site
    obtain ⟨m,r,sh,busy⟩ := want.busy
    have one := Corr.Fix.Overlay.opening_site (winner:=0) _ mem sh busy
    have two := Corr.Fix.Overlay.opening_site (winner:=1) _ mem sh busy
    exact (by decide : (0:Fin 32)≠1) (one.1.trans two.1.symm)
  refine ⟨start+Index.q u 0 0,?_,pc,?_⟩
  · by_contra! bad
    have le : j-start≤Index.q u 0 0 := by omega
    rw [List.getElem?_append_right later] at site
    change (block ++ (Matrix.pickup t.2.1.val c.batch 0 ++ Matrix.close (S.prog.env t) t.2.1.val))[j-start]?=some y at site
    rw [List.getElem?_append_left (le.trans_lt large)] at site
    exact early hu le site want
  rw [Matrix.working,won,List.append_assoc,List.append_assoc,
    List.getElem?_append_right (Nat.le_add_right start _)]
  change (block ++ (Matrix.pickup t.2.1.val c.batch 0 ++ Matrix.close (S.prog.env t) t.2.1.val))[start+Index.q u 0 0-start]?=some (Matrix.score pc t.2.1.val u 0 0)
  rw [Nat.add_sub_cancel_left,List.getElem?_append_left large]
  exact get

end Lachesis.FA4SplitContext.Soft.Order.Route
#print axioms Lachesis.FA4SplitContext.Soft.Order.Route.before_first
