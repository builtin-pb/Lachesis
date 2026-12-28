import Kernels.SpeculativeTree.Prefix
import Kernels.AllReduce.Walk

/-! # Starting a fresh preferred continuation at a phase boundary

The same shared address can answer differently in two phases. A continuation
keeps the actual steps of the next phase until the first forbidden reply.
At a shorter phase boundary the rest of the actual run is still available
from exactly the state reached by the continuation. -/

namespace Lachesis.SpeculativeTree.History
open Front Exec Flow

/-- A suffix ending at a state with no valid transition. -/
def Stopping (e : Env Reg Location) (s : State) (rs : List Record) : Prop :=
  ∃ z, Issues e s rs z ∧ ∀ r y, ¬Valid e z r y

structure Phase (e : Env Reg Location) (good : Record → Prop) (s : State) (rs : List Record)
    extends Track e good where
  cut : Nat
  le : cut ≤ rs.length
  start : state 0 = s
  agree : ∀ i, i < cut → rs[i]? = some (recd i)
  running : ∀ i, i < cut → ¬Exited e (state i)
  suffix : ∀ i, i ≤ cut → ∃ z, Issues e (state i) (rs.drop i) z
  stops : Stopping e s rs → ∀ i, i ≤ cut → Stopping e (state i) (rs.drop i)
  boundary : ∀ r, rs[cut]? = some r → recd cut = r ∨ ∃ z, Valid e (state cut) r z
  short : ∀ r, rs[cut]? = some r → ¬good r

namespace Phase
variable {e : Env Reg Location} {good : Record → Prop} {s z : State} {rs : List Record}

private theorem split (good : Record → Prop) (hi : Issues e s rs z) :
    ∃ i ≤ rs.length, ∃ a, Issues e s (rs.take i) a ∧ Issues e a (rs.drop i) z ∧
      (∀ r ∈ rs.take i, good r) ∧ ∀ r, rs[i]? = some r → ¬good r := by
  classical
  induction rs generalizing s with
  | nil => exact ⟨0,le_rfl,s,rfl,hi,by simp,by simp⟩
  | cons r rs ih =>
    by_cases h : good r
    · obtain ⟨a,ha,hi⟩ := hi
      obtain ⟨i,le,b,pre,post,hg,hc⟩ := ih hi
      exact ⟨i+1,Nat.succ_le_succ le,b,⟨a,ha,pre⟩,post,by simpa [h] using hg,hc⟩
    · exact ⟨0,Nat.zero_le _,s,rfl,hi,by simp,by simpa using h⟩

theorem choose (good : Record → Prop) (hi : Issues e s rs z) :
    Nonempty (Phase e good s rs) := by
  obtain ⟨z,hi,stop⟩ : ∃ z, Issues e s rs z ∧ (Stopping e s rs → ∀ r y, ¬Valid e z r y) := by
    by_cases h : Stopping e s rs
    · obtain ⟨z,run,last⟩ := h
      exact ⟨z,run,fun _ => last⟩
    · exact ⟨z,hi,fun h' => (h h').elim⟩
  obtain ⟨i,le,a,pre,post,hg,hc⟩ := split good hi
  have step : ∀ r, rs[i]? = some r → ∃ w, Next e a r w := by
    intro r hr
    have lt := (List.getElem?_eq_some_iff.mp hr).1
    rw [List.drop_eq_getElem_cons lt,(List.getElem?_eq_some_iff.mp hr).2] at post
    obtain ⟨w,hn,_⟩ := post
    exact ⟨w,hn⟩
  obtain ⟨T,start,last,right,get⟩ := AllReduce.Track.extend pre hg _ step
  rw [List.length_take,Nat.min_eq_left le] at last right
  subst a
  have agrees (j : Nat) (hj : j < i) :
      T.recd j = rs[j]'(hj.trans_le le) ∧ Next e (T.state j) (rs[j]'(hj.trans_le le)) (T.state (j+1)) :=
    get (by rw [List.getElem?_take_of_lt hj]; exact List.getElem?_eq_getElem (hj.trans_le le))
  have remain (j) (hj : j ≤ i) : Issues e (T.state j) (rs.drop j) z := by
    induction hj using Nat.decreasingInduction with
    | self => exact post
    | of_succ j hj ih =>
      rw [List.drop_eq_getElem_cons (hj.trans_le le)]
      exact ⟨_,(agrees j hj).2,ih⟩
  refine ⟨⟨T,i,le,start,?_,?_,fun j hj => ⟨z,remain j hj⟩,
    fun h j hj => ⟨z,remain j hj,stop h⟩,right,hc⟩⟩
  · intro j hj
    rw [(agrees j hj).1]; exact List.getElem?_eq_getElem (hj.trans_le le)
  · intro j hj he
    rcases (agrees j hj).2 with hv|hf
    · unfold Valid at hv
      rw [show e.code[_]? = none from he] at hv
      exact hv
    · exact hf.noStep.1 he

end Phase
end Lachesis.SpeculativeTree.History
