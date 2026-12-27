import Kernels.DeepSeekRouter.Sync.RoundCount
import Kernels.DeepSeekRouter.Sync.BarAnswer

/-! # A pending cluster wait has a reply once all 2048 arrivals are done

The arrival and wait instructions are separate. Presence is required
at stage two of each *arrival*, including that of the waiting lane. -/

namespace Lachesis.Router.Stall
open Front Exec

variable {gate : Gate} {S : Launches} {A B : Launched} (σ : Stall gate S A B)
    {t : S.Thread} {i m pc d : Nat} {v : Told} {b : σ.E} {x : Ev Location}

theorem round_answer (blocked : σ.X.Blocked σ.D σ.G b) (ht : t.1.val = 1)
    (rec : (σ.runs t)[i]? = some (Cluster.wait (S:=S) t m pc d v))
    (ev : σ.X.ev b = .own t (t,i) 2 x)
    (all : ∀ u : S.Thread, u.1.val = 1 → ∃ j n site w,
      (σ.runs u)[j]? = some (Cluster.arrive (S:=S) u n site d w) ∧ σ.H.Posted u j 2) : False := by
  classical
  let l := (some 1,Loc.cround 0 d)
  let X := (Counted.finite σ.H.graph l).toFinset
  have hX (a) : a ∈ X ↔ σ.H.X.Arrival l a := by simp [X]
  have hC : σ.H.X.Counted l := by
    have h := σ.H.round_counted t.1 0 d
    rw [ht] at h
    exact h
  have posted (q : Fin 2048) : ∃ a ∈ X, ∃ u : S.Thread,
      σ.H.X.thOf a = some u ∧ 256*u.2.1.val+u.2.2.val = q.val := by
    obtain ⟨u,⟨hu,eq⟩,_⟩ := σ.H.cluster_slot q.isLt
    obtain ⟨j,n,site,w,hr,hp⟩ := all u hu
    have hr' : (σ.H.runs u)[j]? = some (Cluster.arrive (S:=S) u n site d w) := hr
    obtain ⟨a,he⟩ := hp (j:=0) (x:=.acc ⟨[(S.prog.env u).round d],
      .rmw (.strong (.relaxed,.release) .cluster) .rendezvousArrive none (w.own 2)⟩)
      (by rw [ownAt,hr']; rfl)
    rw [σ.H.round_word hu] at he
    exact ⟨a,(hX a).mpr ⟨_,_,_,_,_,he⟩,u,by simp [thOf,he],eq⟩
  choose f hf u hu hq using posted
  have inj : Function.Injective f := by
    intro p q h
    have ht' := hu p
    rw [h,hu q] at ht'
    apply Fin.ext
    rw [← hq p,← hq q,Option.some.inj ht']
  have le : 2048 ≤ X.card := by
    have sub : Finset.univ.image f ⊆ X := by
      intro e he
      obtain ⟨q,_,rfl⟩ := Finset.mem_image.mp he
      exact hf q
    have bound := Finset.card_le_card sub
    rwa [Finset.card_image_of_injective _ inj,Finset.card_univ,Fintype.card_fin] at bound
  obtain ⟨w,ww,wl,last,val⟩ := σ.counted_last hC hX
  obtain ⟨_,_,_,hn,_⟩ := σ.hx.upTo
  obtain ⟨n,j,key,_,at_⟩ := Prog.own_name hn ev
  obtain rfl : i = n := (Prod.mk.inj key).2
  rw [ownAt,rec] at at_
  cases j with
  | succ j => simp [Cluster.wait,Dispatch.rendezvous] at at_
  | zero =>
    have action : x = .acc ⟨[(S.prog.env t).round d],.read (.strong .acquire .cluster)
        (.wait (.reached (S.prog.env t).cluSize)) (v.own 2)⟩ := (Option.some.inj at_).symm
    rw [action,σ.H.round_word ht,σ.H.cluster_size ht] at ev
    apply σ.answer blocked ww wl last rfl val
    · intro l'; simp [In,fp_own ev,Ev.fp,l]; rfl
    simp [acc?,ev,Op.withVal,Op.answers,Cond.eval,le]

end Lachesis.Router.Stall

#print axioms Lachesis.Router.Stall.round_answer
