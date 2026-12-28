import Kernels.FA4Backward.Slots
import Kernels.FA4Backward.Coordinates
import Proofs.Kit.Warp.Count

/-! # A full warp at an answered shuffle

As in AllReduce.Meet.Lanes, count distinct lane numbers. It is enough
to identify the shuffles on the completed stages of a stall. A later
record, still to be justified, cannot add to a previous round. -/

namespace Lachesis.Backward
open Front Exec Setup Warp Script

variable {S : Launches} {t : S.Thread} {m pc x i j k : Nat} {q : Fin 32} {u : Told}
  {H : History S} {κ : Fin S.launches.length} {w c : Nat} {e : H.E}

def History.Present (H : History S) (t : S.Thread) (i : Nat) : Prop :=
  ∃ e k x, H.X.ev e = .own t (t,i) k x

namespace Slots

def Aligned (H : History S) (κ : Fin S.launches.length) (c w m pc : Nat) : Prop :=
  ∀ ⦃t : S.Thread⦄ ⦃i : Nat⦄ ⦃r : Record⦄ ⦃o ins⦄, (H.runs t)[i]? = some r →
    H.Present t i → MeetR r (some κ.val,.meet c w full m) o ins →
    ∃ x q u, r = shuffleRecord t m pc x q u

theorem offer {l o ins}
    (h : MeetR (shuffleRecord (S:=S) t m pc x q u) l o ins) :
    l = (S.prog.env t).meet full m ∧ o = ⟨pc,x % 2^32⟩ ∧ ins = u.ins := by
  obtain ⟨st,hs,he⟩ := h.mem
  unfold shuffleRecord at hs
  dsimp only at hs
  split at hs
  · split at hs <;> simp [StepOut.fail,syncEvs,meetEv] at hs <;>
      rcases hs with (rfl|rfl|rfl) <;> simp [eq_comm] at he <;> exact he
  · simp [StepOut.fail,meetEv] at hs
    rcases hs with rfl|rfl <;> simp [eq_comm] at he
    exact he

theorem access {b : Lachesis.Access Place Empty .thread}
    (h : ((shuffleRecord (S:=S) t m pc x q u).own[k]?).bind (·[j]?) = some (.acc b)) :
    (k = 0 ∧ j = 1 ∧ b = ⟨[(S.prog.env t).meet full m],.rmw .weak .rendezvousArrive none (u.own 0)⟩) ∨
    (k = 1 ∧ j = 0 ∧ b = ⟨[(S.prog.env t).meet full m],.read .weak
      (.wait (.reached ((S.prog.env t).peers full))) (u.own 1)⟩) := by
  unfold shuffleRecord at h
  dsimp only at h
  split at h
  · split at h <;> rcases k with _|_|_|k <;> rcases j with _|_|j <;>
      simp [StepOut.fail,syncEvs,meetEv] at h ⊢ <;> exact h.symm
  · rcases k with _|_|k <;> rcases j with _|j <;> simp [StepOut.fail,meetEv] at h

theorem shape (D : Setup S) (a : Aligned H κ c w m pc)
    {b : Lachesis.Access Place Empty .thread}
    (he : H.X.ev e = .own t (t,i) k (.acc b))
    (hj : ownAt H.runs t i k j = some (.acc b))
    (hl : (some κ.val,Loc.meet c w full m) ∈ b.fp) :
    ∃ x q u, (H.runs t)[i]? = some (shuffleRecord t m pc x q u) ∧
      (S.prog.env t).meet full m = (some κ.val,.meet c w full m) ∧
      ((k = 0 ∧ j = 1 ∧ b = ⟨[(some κ.val,.meet c w full m)],.rmw .weak .rendezvousArrive none (u.own 0)⟩) ∨
      (k = 1 ∧ j = 0 ∧ b = ⟨[(some κ.val,.meet c w full m)],.read .weak
        (.wait (.reached ((S.prog.env t).peers full))) (u.own 1)⟩)) := by
  obtain ⟨r,hi,hj⟩ := Option.bind_eq_some_iff.mp hj
  obtain ⟨st,hk,hb⟩ := Option.bind_eq_some_iff.mp hj
  obtain ⟨o,ins,h⟩ := (named D H t r (List.mem_of_getElem? hi)).1 st
    (List.mem_of_getElem? hk) b (List.mem_of_getElem? hb) hl
  obtain ⟨x,q,u,rfl⟩ := a hi ⟨_,_,_,he⟩ h
  have eq := (offer h).1.symm
  exact ⟨x,q,u,hi,eq,by rw [← eq]; exact access (Option.bind_eq_some_iff.mpr ⟨st,hk,hb⟩)⟩

variable (D : Setup S) (a : Aligned H κ c w m pc)
include D a

theorem counted : H.X.Counted (some κ.val,.meet c w full m) where
  init z hi hl := by
    obtain ⟨l,v,he⟩ := hi
    simp only [In,fp,he,List.mem_singleton] at hl
    subst l
    simp only [wv,he,H.graph.initial_value he]
    exact Launches.init_word κ (l:=.meet c w full m) nofun
  acc e hl hi := by
    have lone : (ids S.Thread (Nat × Nat) (Nat × Nat) Place S.host).Lone
        (some κ.val,.meet c w full m) := inferInstance
    cases he : H.X.ev e with
    | init => exact (hi ⟨_,_,he⟩).elim
    | unit i b =>
      obtain ⟨_,_,_,v,_⟩ := H.graph
      obtain ⟨t, n, u, j, rec, b0, -, hrec, hb0, -, hb⟩ := Prog.unit_name v he
      simp only [Access.mk.injEq] at hb
      obtain ⟨us,hus,hj⟩ := Option.bind_eq_some_iff.mp hb0
      rw [In,fp_unit he,hb.1] at hl
      exact ((named D H t rec (List.mem_of_getElem? hrec)).2 _
        (List.mem_of_getElem? hus) b0 (List.mem_of_getElem? hj) (lone.mem.mp hl)).elim
    | own t rr k x =>
      have h : (some κ.val,Loc.meet c w full m) ∈ x.fp := lone.mem.mp (by rwa [In,fp_own he] at hl)
      cases x <;> try contradiction
      case meet l x ins =>
        cases List.mem_singleton.mp h
        exact .inr (.inl ⟨_,_,_,_,_,rfl⟩)
      case acc b =>
        obtain ⟨i,j,rfl,hj⟩ := H.own he
        obtain ⟨_,_,_,_,_,⟨rfl,_,rfl⟩|⟨rfl,_,rfl⟩⟩ := shape D a he hj h
        · exact .inl ⟨_,_,_,_,_,he⟩
        · exact .inr (.inr ⟨_,_,_,_,_,_,rfl⟩)

def laneOf (H : History S) (a : H.E) : Fin 32 :=
  ((H.X.thOf a).map (fun t => (S.prog.env t).lane)).getD 0

theorem arrival (h : H.X.Arrival (some κ.val,.meet c w full m) e) :
    ∃ t : S.Thread, ∃ i x q u,
      (H.runs t)[i]? = some (shuffleRecord t m pc x q u) ∧
      (S.prog.env t).meet full m = (some κ.val,.meet c w full m) ∧
      laneOf H e = (S.prog.env t).lane ∧
      H.X.ev e = .own t (t,i) 0 (.acc ⟨[(some κ.val,.meet c w full m)],.rmw .weak .rendezvousArrive none (u.own 0)⟩) := by
  obtain ⟨t,rr,k,s,v,he⟩ := h
  obtain ⟨i,j,rfl,hj⟩ := H.own he
  obtain ⟨x,q,u,hi,eq,⟨rfl,_,hb⟩|⟨_,_,hb⟩⟩ := shape D a he hj (.head _)
  · rw [hb] at he
    exact ⟨_,_,_,_,_,hi,eq,by simp [laneOf,thOf,he],he⟩
  cases hb

theorem same_lane {e' : H.E}
    (h : H.X.Arrival (some κ.val,.meet c w full m) e)
    (h' : H.X.Arrival (some κ.val,.meet c w full m) e')
    (eq : laneOf H e = laneOf H e') : e = e' := by
  obtain ⟨t,i,x,q,u,hi,ht,h1,he⟩ := arrival D a h
  obtain ⟨v,j,y,p,z,hj,hv,h2,hf⟩ := arrival D a h'
  rw [h1,h2] at eq
  have ln := congrArg Fin.val eq
  rw [lane_val,lane_val] at ln
  have same := ht.trans hv.symm
  simp only [shuffle_slot,Prod.mk.injEq,Option.some.injEq,Loc.meet.injEq] at same
  obtain ⟨lk,ct,wr,-⟩ := same
  obtain rfl : t = v := thread_ext lk ct (by unfold lane at ln; unfold warp at wr; omega)
  have first {x q u} (h : (H.runs t)[i]? = some (shuffleRecord t m pc x q u)) :
      MeetR (shuffleRecord t m pc x q u) (some κ.val,.meet c w full m) ⟨pc,x % 2^32⟩ u.ins :=
    ⟨0,0,by rw [← ht]; exact shuffle_head⟩
  have second : MeetR (shuffleRecord t m pc y p z) (some κ.val,.meet c w full m) ⟨pc,y % 2^32⟩ z.ins :=
    ⟨0,0,by rw [← ht]; exact shuffle_head⟩
  obtain rfl : i = j := by
    rcases lt_trichotomy i j with lt|eq|gt
    · exact (Nat.lt_irrefl _ (order hi (first hi) hj second lt)).elim
    · exact eq
    · exact (Nat.lt_irrefl _ (order hj second hi (first hi) gt)).elim
  obtain ⟨name,inj,_,valid,_⟩ := H.graph
  have one {e : H.E} {v} (ev : H.X.ev e = .own t (t,i) 0 (.acc
      ⟨[(some κ.val,.meet c w full m)],.rmw .weak .rendezvousArrive none v⟩)) :
      name e = .own t i 0 1 := by
    obtain ⟨n,j,eq,hname,h⟩ := Prog.own_name valid ev
    obtain rfl : i = n := (Prod.mk.inj eq).2
    obtain ⟨_,_,_,_,_,⟨_,rfl,_⟩|⟨_,_,_⟩⟩ := shape D a ev h (.head _)
    · exact hname
    contradiction
  exact inj ((one he).trans (one hf).symm)
open Classical in
theorem lanes {q : S.Thread} {r k v}
    (ev : H.X.ev e = .own q r k
      (.acc ⟨[(some κ.val,.meet c w full m)],.read .weak (.wait (.reached 32)) v⟩))
    (z : Fin 32) :
    ∃ a, H.X.Arrival (some κ.val,.meet c w full m) a ∧ (laneOf H) a = z := by
  let l := (some κ.val,Loc.meet c w full m)
  let A := (Counted.finite H.graph l).toFinset
  have all (a : H.E) : a ∈ A ↔ H.X.Arrival l a := by simp [A]
  obtain ⟨orig,ha,-,le⟩ := (counted D a).source H.ok all (by decide) ev
  have lt : (A.filter (H.X.co · orig)).card < A.card := by
    apply Finset.card_lt_card
    refine ⟨Finset.filter_subset _ _,fun h => ?_⟩
    exact H.ok.wf.co_irrefl _ (Finset.mem_filter.mp (h ha)).2
  have inj : Set.InjOn (laneOf H) (↑A) := by
    intro e he f hf
    exact same_lane D a ((all _).mp he) ((all _).mp hf)
  have univ : A.image (laneOf H) = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_image_iff.mpr inj,Fintype.card_fin]
    have bound := Finset.card_le_univ (A.image (laneOf H))
    rw [Finset.card_image_iff.mpr inj,Fintype.card_fin] at bound
    omega
  obtain ⟨e,he,hz⟩ := Finset.mem_image.mp (show z ∈ A.image (laneOf H) by simp [univ])
  exact ⟨_,(all _).mp he,hz⟩

#print axioms lanes

end Slots
end Lachesis.Backward
