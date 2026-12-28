import Kernels.FA4SplitContext.InputStatsEnds
import Kernels.FA4SplitContext.CorrWord

/-! # Dynamic index of a read in either correction data array

There is one scale for each later score, then two words for the
whole row. Each pair of rounds in the script has variable length,
so use the cursor of the chosen sweep at every step. -/
namespace Lachesis.FA4SplitContext.Tile.Input.Stats
open Front Flow Prepare Corr.Fix Corr.Fix.Block
open Corr.Fix.Output (atByte used)
open Dispatch (Location Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {B : Block c} {t : S.Thread}
  {u i n d : Nat} {y : Entry Location} {xs ys : List (Entry Location)}

def Points (H : History c S p f a) (B : Block c) (t : S.Thread)
    (i : Nat) (xs : List (Entry Location)) :=
  ∀ ⦃j y m r x o⦄, xs[j]? = some y → y.shape m r → used o → Seen r x o →
    (∃ u<2, ∃ n d, B.Word n d ∧ i+j = B.wordAt H t n u d) ∨
    (2432≤o ∧ (B.earlyActions p f t (B.factors H t)).length ≤ i+j ∧
      ∃ u<2, y ∈ B.distribution p.ℓ t.2.1.val t.2.2.val u (B.packed H t u))

namespace Points
theorem quiet (h : ∀ y ∈ xs, Quiet y) : Points H B t i xs := by
  intro _ _ _ _ _ _ get shape yes hit
  exact (h _ (List.mem_of_getElem? get) shape yes hit).elim

theorem append (left : Points H B t i xs) (right : Points H B t (i+xs.length) ys) :
    Points H B t i (xs++ys) := by
  intro j y m r x o get shape yes hit
  by_cases lt : j<xs.length
  · rw [List.getElem?_append_left lt] at get
    exact left get shape yes hit
  rw [List.getElem?_append_right (by omega)] at get
  rw [show i+j=i+xs.length+(j-xs.length) by omega]
  exact right get shape yes hit

theorem skip (h : Quiet y) (tail : Points H B t (i+1) xs) : Points H B t i (y::xs) :=
  append (xs:=[y]) (.quiet (by simpa using h)) tail

theorem scalar (hu : u<2) (word : B.Word n d) (eq : i=B.wordAt H t n u d)
    (tail : Points H B t (i+1) xs) : Points H B t i (y::xs) := by
  rintro (_|j) y m r x o get shape yes hit
  · exact .inl ⟨_,hu,n,d,word,eq⟩
  rw [show i+(j+1)=i+1+j by omega]
  exact tail get shape yes hit

variable (H B t)

private theorem one_phase {r} (lt : r<turns c B.b B.s) (hu : u<2) :
    Points H B t (cursor H B (B.roundIndex r u) t) (one t (B.factors H t r) u) := by
  let j := turns c B.b B.s-1-r
  have hj : j<turns c B.b B.s := by unfold j; omega
  rw [Corr.Fix.one]
  refine .append (.skip .bar (.scalar hu (n:=j+1) (d:=0)
    ⟨by omega,by omega,.inl rfl⟩ ?_ (.skip .meeting (.quiet ?_))))
    (.quiet (by simp [signal,Quiet.post]))
  · rw [wordAt,slotAt,if_neg (by omega),if_pos (by omega),Nat.add_sub_cancel]
    rfl
  split
  · simp
  exact sweep_

private theorem loop (le : n≤turns c B.b B.s) :
    Points H B t (cursor H B (2*(turns c B.b B.s-n)) t) (series t (B.factors H t) n) := by
  induction n with
  | zero => exact .quiet (by simp [series])
  | succ j ih =>
    have lt : j < turns c B.b B.s := le
    have at0 : B.roundIndex j 0 = 2*(turns c B.b B.s-(j+1)) := by unfold roundIndex; omega
    have at1 : B.roundIndex j 1 = B.roundIndex j 0+1 := rfl
    have at2 : 2*(turns c B.b B.s-j) = B.roundIndex j 1+1 := by unfold roundIndex; omega
    rw [series,← at0]
    refine .append (one_phase H B t lt (by decide)) ?_
    rw [← Block.advance H B t _ (by decide),← at1]
    refine .append (one_phase H B t lt (by decide)) ?_
    rw [← Block.advance H B t _ (by decide),← at2]
    exact ih lt.le

private theorem last (hu : u<2) :
    Points H B t (B.outIndex H t u) (B.stageOut p.ℓ t u (B.finals H t u) (B.packed H t u)) := by
  rw [stageOut,stats]
  let n := turns c B.b B.s+1
  have start : B.wordAt H t n u 0 = B.outIndex H t u+2 := by
    rw [wordAt,slotAt,if_neg (by unfold n; omega),if_neg (by unfold n; omega)]
  have next : B.wordAt H t n u 1 = B.outIndex H t u+3 := by
    rw [wordAt,slotAt,if_neg (by unfold n; omega),if_neg (by unfold n; omega)]
  refine .append (.skip .post (.skip .bar
      (.scalar hu (n:=n) (d:=0) ⟨Nat.succ_pos _,Nat.lt_succ_self _,.inl rfl⟩ start.symm
      (.scalar hu (n:=n) (d:=1) ⟨Nat.succ_pos _,Nat.lt_succ_self _,.inr ⟨rfl,rfl⟩⟩ next.symm
      (.skip .post (.skip .wait (.skip .fence (.skip .fence (.quiet (by simp))))))))))
    (.append (.quiet published) ?_)
  intro j y m r x o get shape yes hit
  have mem := List.mem_of_getElem? get
  refine .inr ⟨output _ mem shape yes hit,?_,u,hu,mem⟩
  have bound : (B.earlyActions p f t (B.factors H t)).length ≤ B.outIndex H t u := by
    simp only [outIndex]; split <;> omega
  omega

theorem itinerary (warp : t.2.2.val/128=2) : Points H B t 0 (B.itinerary H t) := by
  rw [Block.itinerary,separate,earlyActions,← List.append_assoc]
  refine .append (.append (.quiet (early warp)) ?_) ?_
  · rw [Nat.zero_add,List.length_append,← show cursor H B 0 t =
        (startup c f t (t.2.2.val/32)).length+(cue c p t B.b).length by rw [cursor]]
    have h := loop H B t (le_refl _)
    rw [Nat.sub_self,Nat.mul_zero] at h
    exact h
  rw [Nat.zero_add,List.append_assoc]
  change Points H B t (B.outIndex H t 0) (B.ending _ _ _ _ _)
  refine .append (last H B t (u:=0) (by decide)) ?_
  rw [show B.outIndex H t 0 +
    (B.stageOut p.ℓ t 0 (B.finals H t 0) (B.packed H t 0)).length = B.outIndex H t 1 from rfl]
  exact .append (last H B t (u:=1) (by decide))
    (.quiet (List.forall_mem_append.mpr ⟨logs_,hand⟩))

end Points
end Lachesis.FA4SplitContext.Tile.Input.Stats
#print axioms Lachesis.FA4SplitContext.Tile.Input.Stats.Points.itinerary
