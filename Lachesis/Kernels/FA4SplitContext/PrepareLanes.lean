import Kernels.FA4SplitContext.PrepareCounted
import Kernels.AllReduce.Meet.Steps
import Kernels.AllReduce.Ring.Thread
/-! # The lane behind each vote and shuffle operand

Any issued offer advances the meeting number, including a refused
one. A lane cannot contribute twice. A returned count of thirty-two
therefore supplies an offer from every lane of the warp. -/

namespace Lachesis.FA4SplitContext.History
open Front Exec Warp
open Dispatch (Location)
open AllReduce.Meet (advance through)
variable {call : Call} {S : Launches} {A B C : Launched} (H : History call S A B C) {t : S.Thread}
    {i j k μ m w c : Nat} {x y : Offer} {a b : Offers} {l : Location}

private theorem before_meet
    (left : ownAt H.runs t i 0 0 = some (.meet l x a))
    (right : ownAt H.runs t j 0 0 = some (.meet l y b)) (lt : i < j) : False := by
  obtain ⟨_,hz⟩ := H.issued.1 t
  obtain ⟨u,hu,hx⟩ := Option.bind_eq_some_iff.mp left
  obtain ⟨v,hv,hy⟩ := Option.bind_eq_some_iff.mp right
  obtain ⟨_,_,_,step,tail⟩ := issues_at hz hu
  have at_j : ((H.runs t).drop (i+1))[j-(i+1)]? = some v := by
    rw [List.getElem?_drop,Nat.add_sub_of_le lt]
    exact hv
  obtain ⟨_,_,pre,step',_⟩ := issues_at tail at_j
  obtain ⟨_,h₁,eq⟩ := advance step (l := l) (o := x) (ins := a) ⟨0,0,hx⟩
  obtain ⟨_,h₂,_⟩ := advance step' (l := l) (o := y) (ins := b) ⟨0,0,hy⟩
  have same := h₁.symm.trans h₂
  simp only [meet,Prod.mk.injEq,Loc.meet.injEq] at same
  have := through pre
  omega

theorem offer_once
    (left : ownAt H.runs t i 0 0 = some (.meet l x a))
    (right : ownAt H.runs t j 0 0 = some (.meet l y b)) : i = j ∧ x = y ∧ a = b := by
  rcases lt_trichotomy i j with lt|rfl|gt
  · exact (H.before_meet left right lt).elim
  · cases left.symm.trans right; exact ⟨rfl,rfl,rfl⟩
  · exact (H.before_meet right left gt).elim

def laneOf (e : H.E) : Fin 32 :=
  ((H.X.thOf e).map (fun t => (S.prog.env t).lane)).getD 0

theorem laneOf_own {e : H.E} {a : Ev Location} (he : H.X.ev e = .own t (t,i) k a) :
    H.laneOf e = (S.prog.env t).lane := by simp [laneOf,thOf,he]

variable {κ : Fin S.launches.length} (G : H.Meetings κ)
include G
theorem same_lane {e f : H.E}
    (h : H.X.Arrival (some κ.val,.meet c w μ m) e)
    (h' : H.X.Arrival (some κ.val,.meet c w μ m) f)
    (eq : H.laneOf e = H.laneOf f) : e = f := by
  obtain ⟨t,i,_,_,_,_,ht,he,ho⟩ := Prepare.arrival H G h
  obtain ⟨u,j,_,_,_,_,hu,hf,hv⟩ := Prepare.arrival H G h'
  rw [H.laneOf_own he,H.laneOf_own hf] at eq
  have lane := congrArg Fin.val eq
  simp only [Env.lane,env_tid] at lane
  have warp := ht.symm.trans hu
  simp only [meet,Prod.mk.injEq,Option.some.injEq,Loc.meet.injEq] at warp
  obtain rfl : t = u := AllReduce.thread_ext warp.1 warp.2.1 (by omega)
  obtain rfl := (H.offer_once ho hv).1
  exact Prepare.same_arrival H G he hf

open Classical in
theorem lane_joined (ht : t.1.val = κ.val) {sem v} {e : H.E}
    (ev : H.X.ev e = .own t (t,i) k
      (.acc ⟨[(S.prog.env t).meet full m],.read sem (.wait (.reached 32)) v⟩))
    (z : Fin 32) :
    ∃ u : S.Thread, ∃ a b sm y o ins,
      u.1.val=t.1.val ∧ u.2.1.val=t.2.1.val ∧ u.2.2.val/32=t.2.2.val/32 ∧ u.2.2.val%32=z.val ∧
      H.X.ev a = .own u (u,b) 0
        (.acc ⟨[(S.prog.env t).meet full m],.rmw sm .rendezvousArrive none y⟩) ∧
      ownAt H.runs u b 0 0 = some (.meet ((S.prog.env t).meet full m) o ins) := by
  rw [meet] at ev ⊢
  let l := (some t.1.val,Loc.meet t.2.1.val (t.2.2.val/32) full m)
  let A := (Counted.finite H.graph l).toFinset
  have all (a : H.E) : a ∈ A ↔ H.X.Arrival l a := by simp [A]
  obtain ⟨a,ha,-,le⟩ := (show H.X.Counted l from by unfold l; rw [ht]; exact Prepare.counted H G ..).source H.ok all (by decide : 0 < 32) ev
  have lt : (A.filter (H.X.co · a)).card < A.card := by
    apply Finset.card_lt_card
    refine ⟨Finset.filter_subset _ _,fun h => ?_⟩
    exact H.ok.wf.co_irrefl _ (Finset.mem_filter.mp (h ha)).2
  have prep {e : H.E} (he : H.X.Arrival l e) :
      H.X.Arrival (some κ.val,.meet t.2.1.val (t.2.2.val/32) full m) e := by
    unfold l at he
    rwa [ht] at he
  have inj : Set.InjOn H.laneOf (↑A) := by
    intro e he f hf
    exact H.same_lane G (prep ((all _).mp he)) (prep ((all _).mp hf))
  have univ : A.image H.laneOf = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_image_iff.mpr inj,Fintype.card_fin]
    have bound := Finset.card_le_univ (A.image H.laneOf)
    rw [Finset.card_image_iff.mpr inj,Fintype.card_fin] at bound
    omega
  obtain ⟨a,ha,hz⟩ := Finset.mem_image.mp (show z ∈ A.image H.laneOf by simp [univ])
  obtain ⟨u,b,sm,y,o,ins,loc,he,offer⟩ := Prepare.arrival H G (prep ((all _).mp ha))
  have lane := congrArg Fin.val ((H.laneOf_own he).symm.trans hz)
  simp only [Env.lane,env_tid] at lane
  simp only [meet,Prod.mk.injEq,Option.some.injEq,Loc.meet.injEq] at loc
  rw [ht]
  exact ⟨_,_,_,_,_,_,_,loc.1.symm,loc.2.1.symm,loc.2.2.1.symm,lane,he,offer⟩

end Lachesis.FA4SplitContext.History
#print axioms Lachesis.FA4SplitContext.History.lane_joined
