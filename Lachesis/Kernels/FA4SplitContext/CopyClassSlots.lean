import Kernels.FA4SplitContext.CopyClassBlank
import Kernels.FA4SplitContext.CopyClassInfo

/-! # Inverse of the loader positions
There are 39 entries before the loop, including two query strips and the
map acquire. Each later pair occupies 18 entries. -/
namespace Lachesis.FA4SplitContext.Tile.Loader.Bank
open Front Flow Prepare
open Dispatch (Location Record)
variable {e : Env Reg Location} {c : FA4SplitContext.Call} {k fk : KLaunch}
  {x h b pair lo hi j i u d m top n a l : Nat} {y : Entry Location} {r : Record}

inductive Place (n : Nat) : Nat → Prop where
  | k_open {j : Nat} (hj : j<n) : Place n (Index.key j+3)
  | k_copy {j d : Nat} (hj : j<n) (hd : d<3) : Place n (Index.key j+(5+2*d))
  | q_copy {u d : Nat} (hu : u<2) (hd : d<3) : Place n (Index.query u+(5+2*d))
  | v_open {j : Nat} (hj : j<n) : Place n (Index.value j+3)
  | v_copy {j d : Nat} (hj : j<n) (hd : d<2) : Place n (Index.value j+(5+2*d))

private theorem later (hj : j+1<n)
    (get : (issuePair c k fk e e.lane x b h a l)[i]?=some y)
    (sh : y.shape m r) (need : Wanted r) : Place n (Index.key (j+1)+i) := by
  have lt := (List.getElem?_eq_some_iff.mp get).1
  have small : i<18 := by simpa [issuePair,beginKV,keys,values,byWinner] using lt
  simp only [issuePair,beginKV,keys,values,byWinner,if_pos rfl,
    List.cons_append,List.nil_append] at get
  interval_cases i <;> cases get
  all_goals first | exact (Plain.wait sh need).elim | exact (Plain.meeting sh need).elim | skip
  · exact .k_open hj
  · exact .k_copy hj (d:=0) (by decide)
  · exact .k_copy hj (d:=1) (by decide)
  · exact .k_copy hj (d:=2) (by decide)
  · rw [show Index.key (j+1)+13=Index.value (j+1)+3 by unfold Index.key Index.value; split <;> omega]
    exact .v_open hj
  · rw [show Index.key (j+1)+15=Index.value (j+1)+(5+2*0) by unfold Index.key Index.value; split <;> omega]
    exact .v_copy hj (d:=0) (by decide)
  rw [show Index.key (j+1)+17=Index.value (j+1)+(5+2*1) by unfold Index.key Index.value; split <;> omega]
  exact .v_copy hj (d:=1) (by decide)

private theorem loop {start iter count}
    (hj : j+1+count=n)
    (get : (moreKeys c k fk e e.lane x b h top count start iter)[i]?=some y)
    (sh : y.shape m r) (need : Wanted r) : Place n (Index.key (j+1)+i) := by
  induction count generalizing j i start iter with
  | zero => simp [moreKeys] at get
  | succ count ih =>
    rw [moreKeys] at get
    have len : (issuePair c k fk e e.lane x b h start (c.k b+64*(top-iter))).length=18 := by
      simp [issuePair,beginKV,keys,values,byWinner]
    by_cases lt : i<18
    · rw [List.getElem?_append_left (by omega)] at get
      exact later (by omega) get sh need
    rw [List.getElem?_append_right (by omega),len] at get
    rw [show Index.key (j+1)+i=Index.key (j+1+1)+(i-18) by
      rw [← Index.val_key,← Index.val_key,Index.value,Index.value]; omega]
    exact ih (by omega) get

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1600000 in
theorem slots (ne : b≠4294967295)
    (get : (copies e e.lane c k fk x b pair h 4294967295 lo hi)[i]?=some y)
    (sh : y.shape m r) (need : Wanted r) : Place (hi-1-lo+1) i := by
  rw [copies] at get
  by_cases small : i<39
  · simp only [keys,queries,values,byWinner,beginKV,beginQ,if_pos rfl,acquireAt,if_neg ne,
      List.cons_append,List.nil_append] at get
    interval_cases i <;> cases get
    all_goals first
      | exact (Plain.wait sh need).elim
      | exact (Plain.meeting sh need).elim
      | exact (Plain.fence sh need).elim
      | exact (Plain.arrive (by decide) sh need).elim
      | skip
    · exact .k_open (j:=0) (by omega)
    · exact .k_copy (j:=0) (d:=0) (by omega) (by decide)
    · exact .k_copy (j:=0) (d:=1) (by omega) (by decide)
    · exact .k_copy (j:=0) (d:=2) (by omega) (by decide)
    · exact .q_copy (u:=0) (d:=0) (by decide) (by decide)
    · exact .q_copy (u:=0) (d:=1) (by decide) (by decide)
    · exact .q_copy (u:=0) (d:=2) (by decide) (by decide)
    · exact .q_copy (u:=1) (d:=0) (by decide) (by decide)
    · exact .q_copy (u:=1) (d:=1) (by decide) (by decide)
    · exact .q_copy (u:=1) (d:=2) (by decide) (by decide)
    · exact .v_open (j:=0) (by omega)
    · exact .v_copy (j:=0) (d:=0) (by omega) (by decide)
    exact .v_copy (j:=0) (d:=1) (by omega) (by decide)
  suffices tail : ∀ ls : List (Entry Location), ls.length=39 →
      (ls ++ moreKeys c k fk e e.lane x b h (hi-2) (hi-1-lo) 2 0)[i]?=some y →
      Place (hi-1-lo+1) i by
    refine tail _ ?_ get
    simp only [keys,queries,values,byWinner,beginKV,beginQ,if_pos rfl,acquireAt,if_neg ne]
    rfl
  intro ls len hit
  rw [List.getElem?_append_right (by omega),len] at hit
  have here := loop (j:=0) (n:=hi-1-lo+1) (by omega) hit sh need
  rw [show Index.key (0+1)+(i-39)=i by rw [← Index.val_key,Index.value];omega] at here
  exact here

end Lachesis.FA4SplitContext.Tile.Loader.Bank
#print axioms Lachesis.FA4SplitContext.Tile.Loader.Bank.slots
