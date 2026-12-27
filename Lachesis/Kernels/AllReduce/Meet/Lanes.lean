import Kernels.AllReduce.Meet.Counter
import Kernels.AllReduce.Meet.Once

/-! # A count of 32 means every lane

Project the finite set of arrivals to the 32 lanes. A given counter identifies the warp. Its arrival events are distinct by lane, so a returned wait implies the image is the entire warp. -/

namespace Lachesis.AllReduce.History
open Front Exec

variable {S : Launches} {C : Calls} {H : History S C} {e : H.E}
  {κ : Fin S.launches.length} {w c m i k : Nat} {t : S.Thread}

def laneOf (H : History S C) (a : H.E) : Fin 32 :=
  ((H.X.thOf a).map (fun t => (S.prog.env t).lane)).getD 0

theorem laneOf_own {a : Ev Location} (he : H.X.ev e = .own t (t,i) k a) :
    H.laneOf e = (S.prog.env t).lane := by simp [laneOf,thOf,he]

variable (P : ∀ t, H.Prefix t) (aligned : ∀ t, (P t).Aligned) (K : PushPlans P) (N : NormPlans P)
include aligned K N

theorem arrival (h : H.X.Arrival (some κ.val,.meet c w full m) e) :
    ∃ t : S.Thread, ∃ i x y, i < (P t).cut ∧ Meet.Stages (S:=S) t m x y ((P t).recd i) ∧
      (some κ.val,Loc.meet c w full m) = (S.prog.env t).meet full m ∧
      H.X.ev e = .own t (t,i) 0 (.acc ⟨[(some κ.val,.meet c w full m)],.rmw .weak .rendezvousArrive none (y.own 0)⟩) := by
  obtain ⟨_,_,_,_,_,ev⟩ := h
  have hl : H.X.In e (some κ.val,.meet c w full m) := by
    simp [In,fp_own ev,Ev.fp,Launches.byte_own]
  have mem : H.X.IsMemOp e := .inr (by simp [Writes,acc?,ev,Op.writes])
  obtain ⟨t,i,x,y,-,st,eq,he|he⟩ := meet_mem P aligned K N hl (not_init_own ev) mem
  · exact ⟨_,_,_,_,(P t).seen (aligned t) he,st,eq,he⟩
  · cases ev.symm.trans he

theorem same_lane {e' : H.E}
    (h : H.X.Arrival (some κ.val,.meet c w full m) e)
    (h' : H.X.Arrival (some κ.val,.meet c w full m) e')
    (eq : H.laneOf e = H.laneOf e') : e = e' := by
  obtain ⟨t,i,x,y,hi,s,ht,he⟩ := arrival P aligned K N h
  obtain ⟨u,j,x',y',hj,s',hu,he'⟩ := arrival P aligned K N h'
  rw [laneOf_own he,laneOf_own he'] at eq
  have lane := congrArg Fin.val eq
  simp only [Env.lane,env_tid] at lane
  have warp := ht.symm.trans hu
  simp only [meet,Prod.mk.injEq,Option.some.injEq,Loc.meet.injEq] at warp
  obtain rfl : t = u := thread_ext warp.1 warp.2.1 (by omega)
  obtain rfl := Meet.once (P t).running s s' hi hj
  exact Meet.same (aligned t) s he he'

open Classical in
theorem lanes {q : S.Thread} {r k v}
    (ev : H.X.ev e = .own q r k
      (.acc ⟨[(some κ.val,.meet c w full m)],.read .weak (.wait (.reached 32)) v⟩))
    (z : Fin 32) :
    ∃ a, H.X.Arrival (some κ.val,.meet c w full m) a ∧ H.laneOf a = z := by
  let l := (some κ.val,Loc.meet c w full m)
  let A := (Counted.finite H.graph l).toFinset
  have all (a : H.E) : a ∈ A ↔ H.X.Arrival l a := by simp [A]
  obtain ⟨a,ha,-,le⟩ := (counted P aligned K N κ c w m).source H.ok all (by decide) ev
  have lt : (A.filter (H.X.co · a)).card < A.card := by
    apply Finset.card_lt_card
    refine ⟨Finset.filter_subset _ _,fun h => ?_⟩
    exact H.ok.wf.co_irrefl _ (Finset.mem_filter.mp (h ha)).2
  have inj : Set.InjOn H.laneOf (↑A) := by
    intro e he f hf
    exact same_lane P aligned K N ((all _).mp he) ((all _).mp hf)
  have univ : A.image H.laneOf = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_image_iff.mpr inj,Fintype.card_fin]
    have bound := Finset.card_le_univ (A.image H.laneOf)
    rw [Finset.card_image_iff.mpr inj,Fintype.card_fin] at bound
    omega
  obtain ⟨e,he,hz⟩ := Finset.mem_image.mp (show z ∈ A.image H.laneOf by simp [univ])
  exact ⟨_,(all _).mp he,hz⟩

#print axioms lanes

end Lachesis.AllReduce.History
