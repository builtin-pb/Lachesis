import Kernels.FA4SplitContext.StartPending
import Kernels.FA4SplitContext.StartReach
import Kernels.FA4SplitContext.W15Counted

/-! # Every blocked setup wait needs a lower rank from another lane -/
namespace Lachesis.FA4SplitContext.Tile.Start
open Front Flow Prepare Exec
open Dispatch (Location Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {t u : S.Thread}
  {H : History c S p f a} {i j k l m n w pc : Nat} {r : Record} {x : Entry Location} {z : State}
  {P : SetupPath H t z}

variable {σ : Stall c S p f a} {b : σ.E} {y : Ev Location} {o : Access Location Empty .thread}
variable {Q : SetupPath σ.H t z}

def Missing (H : History c S p f a) (n : Nat) :=
  ¬∀ u : S.Thread, u.1.val=1 → Reached H u n

theorem unmet (rnd : σ.Round 1) (ht : t.1.val=1) (wait : σ.Waiting t b)
    (ev : σ.X.ev b = .own t (t,i) k y)
    (pt : Combine.Point Q i j) (hx : (startup c f t (t.2.2.val/32))[j]? = some x)
    (one : x.meets=1) (phase_ : WaitingFor σ t b i
      (meetings ((startup c f t (t.2.2.val/32)).take j)) x) :
    ∃ n, Reached σ.H t n ∧ Missing σ.H n := by
  have blocked := rnd.blocked t ht b wait
  have posted : ∀ h < i, ∀ k, σ.H.Posted t h k := fun _ lt _ => σ.before wait.1 ev (.inl lt)
  rcases phase_ with ⟨warp,⟨_,event⟩|⟨pc,v,y',rfl,where_,event,hr⟩⟩
  · refine ⟨2*W15.key x.pc,at_wait ht pt hx posted warp (by omega) (fun h => by omega),?_⟩
    intro all
    refine σ.meet_answer_counted ?_ blocked event ?_
    · rw [History.meet,ht]
      exact W15.counted σ.H _ _ _ _
    intro u hu _ uw
    have launch := (congrArg Fin.val hu).trans ht
    obtain ⟨h,x',hit,yes,same,eq⟩ := peer_meeting σ.H ht launch hx one
    rw [← uw] at hit
    have hc := (all u launch hit yes).1 (by rw [same])
    rw [uw,eq] at hc
    exact hc
  have ord := phase (P:=Q) ht pt.upper where_ ⟨_,extended hx,pt⟩
  refine ⟨2*W15.key pc+1,at_wait ht pt hx posted warp le_rfl ?_,?_⟩
  · intro _ pc' eq _
    have same : pc=pc' := congrArg Entry.pc eq
    subst pc'
    exact ⟨_,pc,v,hr,σ.before wait.1 event (.inr ⟨rfl,by decide⟩),ord⟩
  intro all
  apply σ.bar_answer (barriers σ.frame) ht blocked wait.1 hr event
  intro u hu _
  have launch := (congrArg Fin.val hu).trans ht
  have member : barrier (S.prog.env u) pc ∈ startup c f u (u.2.2.val/32) := by
    rcases where_ with rfl|rfl
    · exact (setupBars ..).1
    exact (setupBars ..).2
  obtain ⟨j',other⟩ := List.mem_iff_getElem?.mp member
  obtain ⟨i',pc',v',at_,send,num⟩ := (all u launch other rfl).2 le_rfl pc rfl where_
  exact ⟨i',_,pc',v',at_,send,num.trans ord.symm⟩

theorem waiting (rnd : σ.Round 1) (ht : t.1.val=1) (wait : σ.Waiting t b)
    (ev : σ.X.ev b = .own t (t,i) k y)
    (le : i ≤ Q.pre.length) : ∃ n, Reached σ.H t n ∧ Missing σ.H n := by
  obtain ⟨_,_,_,hn,_⟩ := σ.hx.upTo
  obtain ⟨i',l,key,_,raw⟩ := Prog.own_name hn ev
  obtain rfl : i=i' := (Prod.mk.inj key).2
  change ownAt σ.H.runs _ _ _ _ = _ at raw
  obtain ⟨r,hr,hit⟩ := Option.bind_eq_some_iff.mp raw
  obtain ⟨j,x,pt,hx,sh⟩ := Combine.at_point Q le hr (by rintro rfl; simp at hit)
  obtain ⟨one,pending_⟩ := pending ht wait ev (site (List.mem_of_getElem? hx)) sh hr hit
  have small : j < (startup c f t (t.2.2.val/32)).length := by
    by_contra! big
    rw [List.getElem?_append_right big] at hx
    have eq := List.mem_of_getElem? hx
    rw [List.mem_singleton] at eq
    subst x
    contradiction
  rw [List.getElem?_append_left small] at hx
  rw [List.take_append_of_le_length small.le] at pending_
  exact unmet rnd ht wait ev pt hx one pending_

end Lachesis.FA4SplitContext.Tile.Start
#print axioms Lachesis.FA4SplitContext.Tile.Start.waiting
