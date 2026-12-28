import Kernels.FA4SplitContext.PrepareBarEvents

/-! # Barrier zero in a launch stream

For each executed arrival the records of the same thread before it
include every lower ordinal. Both stages of the immediately preceding
barrier are in the graph by prefix closure, even for the admitted
restriction to the done events of a stall.
-/

namespace Lachesis.FA4SplitContext.History
open Front Exec
variable {S : Launches} {call : Call} {A B C : Launched} (H : History call S A B C) (t : S.Thread) {u : S.Thread}
    {i : Nat} {a b : H.E}

private theorem bar_initial {w : H.E} (hi : H.X.IsInit w)
    (hl : H.X.In w ((S.prog.env t).bar 0)) :
    H.X.wv w = .bar ⟨[],0,(0,none),0⟩ := by
  obtain ⟨l,v,he⟩ := hi
  simp only [In,fp,he,List.mem_singleton] at hl
  subst l
  simp only [wv,he,H.graph.initial_value he]
  rw [bar]
  exact Launches.init_word t.1 (l := .bar t.2.1.val 0) nofun

/-- Stage two has a single position. The graph distinguishes events
by thread, instruction, stage and position. -/
private theorem bar_same {x y} (hr : H.barAt u i)
    (ha : H.X.ev a = .own u (u,i) 2 x) (hb : H.X.ev b = .own u (u,i) 2 y) :
    a = b := by
  obtain ⟨name,inj,_,hn,_⟩ := H.graph
  have one {e z} (he : H.X.ev e = .own u (u,i) 2 z) : name e = .own u i 2 0 := by
    obtain ⟨n,j,eq,hname,ho⟩ := Prog.own_name hn he
    have hni : n = i := congrArg Prod.snd eq.symm
    subst n
    obtain ⟨pc,m,v,hv⟩ := hr
    cases j with
    | zero => exact hname
    | succ j => simp [ownAt,hv,Dispatch.Bar.arrival,barEvs,syncEvs] at ho
  exact inj ((one ha).trans (one hb).symm)

variable {κ : Fin S.launches.length} (G : H.Barriers κ) (ht : t.1.val = κ.val)
include G ht

theorem bar_arrival (ha : H.X.Arrives ((S.prog.env t).bar 0) 0 (S.prog.env t).ctaSize (Lachesis.weight (S.prog.env u)) u a) :
    ∃ i, (S.prog.env u).bar 0 = (S.prog.env t).bar 0 ∧ H.barAt u i ∧
      H.barOrdinal a = H.barIndex u i ∧
      ∃ v, H.X.ev a = .own u (u,i) 2 (.acc ⟨[(S.prog.env t).bar 0],
        .rmw (.strong (.relaxed,.release) .cta) (.bar (0,none) 0 (S.prog.env t).ctaSize (Lachesis.weight (S.prog.env u))) none v⟩) := by
  let lone : (ids S.Thread (Nat × Nat) (Nat × Nat) (Option Nat × Loc) S.host).Lone
      ((S.prog.env t).bar 0) := by rw [bar]; infer_instance
  obtain ⟨_,_,hl,hi⟩ := BarWord.arr_ev ha
  obtain ⟨q,k,v,he⟩ := ha
  obtain ⟨w,i,hc,hr,⟨_,hw⟩|⟨_,_,hw⟩⟩ := H.bar_events t G ht hl hi
  · obtain ⟨rfl,_,_,_⟩ := Event.own.inj (he.symm.trans hw)
    exact ⟨_,hc,hr,by rw [barOrdinal,hw],_,hw⟩
  · have h := he.symm.trans hw
    simp at h

open Classical in
theorem barWord :
    H.X.BarWord ((S.prog.env t).bar 0) (t.1.val,t.2.1.val) 0 (S.prog.env t).ctaSize
      (fun u => Lachesis.weight (S.prog.env u)) H.barOrdinal := by
  refine ⟨fun _ => H.bar_initial t,?_,?_,?_,?_,fun _ _ => weight_pos _,?_⟩
  · intro e hl hi
    obtain ⟨u,i,hc,_,⟨v,h⟩|⟨p,v,h⟩⟩ := H.bar_events t G ht hl hi
    · exact ⟨u,H.bar_cta t hc,.inl ⟨_,_,_,h⟩⟩
    · exact ⟨u,H.bar_cta t hc,.inr ⟨_,_,_,_,h⟩⟩
  · refine ⟨Finset.univ.sup (fun u => (H.runs u).length),?_⟩
    intro u a ha
    obtain ⟨i,_,⟨pc,m,v,hr⟩,ord,_⟩ := H.bar_arrival t G ht ha
    rw [ord]
    exact lt_of_lt_of_le (lt_of_le_of_lt (H.barIndex_le u i)
      (List.getElem?_eq_some_iff.mp hr).1)
      (Finset.le_sup (f := fun u => (H.runs u).length) (Finset.mem_univ u))
  · intro u a b ha hb eq
    obtain ⟨i,_,hi,ea,_,he⟩ := H.bar_arrival t G ht ha
    obtain ⟨j,_,hj,eb,_,hf⟩ := H.bar_arrival t G ht hb
    obtain rfl := H.barIndex_unique u hi hj (ea.symm.trans (eq.trans eb))
    exact H.bar_same hi he hf
  · intro u a ha hp
    obtain ⟨i,hc,_,ord,_,he⟩ := H.bar_arrival t G ht ha
    rw [ord] at hp ⊢
    obtain ⟨j,hj,⟨pc,m,v,hr⟩,prev⟩ := H.barIndex_before u
      (i := i) (j := H.barIndex u i - 1) (by omega)
    have arr : ownAt H.runs u j 2 0 = some (.acc ⟨[(S.prog.env t).bar 0],
        .rmw (.strong (.relaxed,.release) .cta) (.bar (0,none) 0 (S.prog.env t).ctaSize (Lachesis.weight (S.prog.env u))) none (v.own 2)⟩) := by
      rw [ownAt,hr,← hc]; rw [← bar_size t hc]; rfl
    have wait : ownAt H.runs u j 3 0 = some (.acc ⟨[(S.prog.env t).bar 0],
        .read (.strong .acquire .cta) (.wait (.past (v.own 2).phase)) (v.own 3)⟩) := by
      rw [ownAt,hr,← hc]; rfl
    obtain ⟨a',ha'⟩ := H.earlier he (.inl hj) arr
    obtain ⟨b,hb⟩ := H.earlier he (.inl hj) wait
    have rv : H.X.rv a' = v.own 2 := by simp [Exec.rv,acc?,ha',Op.rv?]
    refine ⟨a',b,⟨_,_,_,ha'⟩,?_,?_,H.po ha' hb (.inr ⟨rfl,by decide⟩),H.po hb he (.inl hj)⟩
    · simp only [barOrdinal,ha']
      omega
    · rw [rv]
      exact ⟨_,_,_,hb⟩
  · exact H.bar_weight t _ (fun _ => by simp)

end Lachesis.FA4SplitContext.History
