import Kernels.DeepSeekRouter.Sync.RoundCount
import Proofs.Kit.Counter
import Proofs.Kit.Path

/-! # A returned cluster wait has observed every participant

Use exactly those arrivals up to and including the write supplying the
wait. Their 2048 distinct thread slots cover the cluster. The read from
that write completes an atomic chain from each individual release. -/

namespace Lachesis.Router.History
open Front Exec

variable {gate : Gate} {S : Launches} {A B : Launched} (H : History gate S A B)
    {t u : S.Thread} {d j : Nat} {b : H.E}

open Classical in
private theorem cover {X : Finset H.E} (ha : ∀ e ∈ X, H.X.Arrival (some 1,.cround 0 d) e)
    (hc : 2048 ≤ X.card) (ht : t.1.val = 1) : ∃ e ∈ X, H.X.thOf e = some t := by
  let th := fun e => (H.X.thOf e).getD t
  let slot := fun e => Cluster.slot (S:=S) (th e)
  have owner {e} (he : e ∈ X) : H.X.thOf e = some (th e) ∧ (th e).1.val = 1 ∧ slot e < 2048 := by
    obtain ⟨u,_,_,_,_,hu,_,ev⟩ := H.round_arrived (ha e he)
    have heq : th e = u := by simp [th,thOf,ev]
    have lim := Cluster.limits H hu
    unfold slot
    rw [heq]
    refine ⟨by simp [thOf,ev],hu,?_⟩
    unfold Cluster.slot
    omega
  have inj : Set.InjOn slot (↑X) := by
    intro a ha' b hb' eq
    apply H.same_round_arrival (ha a ha') (ha b hb')
    rw [(owner ha').1,(owner hb').1]
    have un := (H.cluster_slot (owner ha').2.2).unique (y₁:=th a) (y₂:=th b)
    exact congrArg some (un ⟨(owner ha').2.1,rfl⟩ ⟨(owner hb').2.1,eq.symm⟩)
  have image : X.image slot = Finset.range 2048 := by
    apply Finset.eq_of_subset_of_card_le
    · intro i hi
      obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hi
      exact Finset.mem_range.mpr (owner he).2.2
    rw [Finset.card_range,Finset.card_image_iff.mpr inj]
    exact hc
  have lim := Cluster.limits H ht
  have lt : Cluster.slot (S:=S) t < 2048 := by unfold Cluster.slot; omega
  obtain ⟨e,he,eq⟩ := Finset.mem_image.mp (show Cluster.slot (S:=S) t ∈ X.image slot by
    rw [image]; exact Finset.mem_range.mpr lt)
  exact ⟨e,he,(owner he).1.trans (congrArg some ((H.cluster_slot lt).unique
    ⟨(owner he).2.1,eq⟩ ⟨ht,rfl⟩))⟩

open Classical in
theorem round_joined {v : Val} (ht : t.1.val = 1) (hu : u.1.val = 1)
    (hb : H.X.ev b = .own u (u,j) 2 (.acc ⟨[(some 1,.cround 0 d)],
      .read (.strong .acquire .cluster) (.wait (.reached 2048)) v⟩)) :
    ∃ i m pc w a, (H.runs t)[i]? = some (Cluster.arrive (S:=S) t m pc d w) ∧
      H.X.ev a = .own t (t,i) 2 (.acc ⟨[(some 1,.cround 0 d)],
      .rmw (.strong (.relaxed,.release) .cluster) .rendezvousArrive none (w.own 2)⟩) ∧
      H.X.BasePath a b := by
  let l := (some 1,Loc.cround 0 d)
  have hC : H.X.Counted l := by
    have h := H.round_counted u.1 0 d
    rw [hu] at h
    exact h
  let X := (Counted.finite H.graph l).toFinset
  have all (a : H.E) : a ∈ X ↔ H.X.Arrival l a := by simp [X]
  obtain ⟨z,hz,hrf,hle⟩ := hC.source H.ok all (by decide : 0 < 2048) hb
  let Y := insert z (X.filter (H.X.co · z))
  have sub : Y ⊆ X := Finset.insert_subset hz (Finset.filter_subset _ _)
  have card : 2048 ≤ Y.card := by
    have hn : z ∉ X.filter (H.X.co · z) := fun h => H.ok.wf.co_irrefl _ (Finset.mem_filter.mp h).2
    exact hle.trans_eq (Finset.card_insert_of_notMem hn).symm
  obtain ⟨a,ha,hth⟩ := H.cover (d:=d) (fun e he => (all e).mp (sub he)) card ht
  obtain ⟨t',i,m,pc,w,_,hr,he⟩ := H.round_arrived ((all a).mp (sub ha))
  obtain rfl : t' = t := by simpa [thOf,he] using hth
  refine ⟨i,m,pc,w,a,hr,he,?_⟩
  have hfp : H.X.CountedFp [l] X := CountedFp.of_word H.ok
    (fun e hw hl => (hC.writes hw hl).imp_right (all e).mpr) fun e hx => by
      obtain ⟨_,_,_,_,v',hev⟩ := (all e).mp hx
      exact ⟨_,_,_,_,_,v',hev,rfl,fun v => by cases v <;> simp [Upd.eval]⟩
  have hms : H.X.MorallyStrong a b := by
    refine .of_acc he hb (.inr ⟨?_,?_⟩) <;>
      simp [ScopeIncludes,scope?,he,hb,acc?,Op.scope?,H.own_cluster he ht,H.own_cluster hb hu]
  have haw : H.X.AtomicWith z b := by
    obtain ⟨_,_,_,_,_,hw⟩ := (all z).mp hz
    exact AtomicWith.of_obj hw hb rfl rfl
  refine Sync.base ?_ (not_restrictedFence_acc he) (not_restrictedFence_acc hb)
  refine hfp.sync_read H.ok (sub ha) hz ?_ (.of_lone hrf (fun _ hl => by
      simpa [In,fp_own hb,Ev.fp,l,Launches.byte_own] using hl)) haw hms ?_ ?_ hms ?_
  · rcases Finset.mem_insert.mp ha with rfl|ha
    · exact .inl rfl
    exact .inr (Finset.mem_filter.mp ha).2
  · exact ⟨by simp [rel,acc?,he,Op.rel], .inl rfl⟩
  · exact ⟨heads_own hb rfl (by simp [Op.query]),by simp [acq,acc?,hb,Op.acq],.inl rfl⟩
  · rintro rfl; rw [he] at hb; simp at hb

end Lachesis.Router.History
