import Kernels.MoeDispatch.Meet.Lanes
import Kernels.MoeDispatch.Bar.Rounds
import Proofs.Kit.Counter
import Proofs.Kit.Path

/-! # An ordered rendezvous of a full warp

A wait for 32 has read after every arrival. The release of any
one lane therefore synchronizes with that acquire, via the chain
of arrivals in coherence order. -/

namespace Lachesis.Dispatch.History
open Front Exec

variable {S : Launches} {C : Calls} (H : History S C) {t u : S.Thread}
    {a b : H.E} {m i j k : Nat} {v y : Val}

theorem warp_path (launchEq : u.1.val = t.1.val) (blockEq : u.2.1.val = t.2.1.val)
    (ha : H.X.ev a = .own u (u,i) 0 (.acc ⟨[(S.prog.env t).meet full m],
      .rmw (.strong (.relaxed,.release) .cta) .rendezvousArrive none y⟩))
    (hb : H.X.ev b = .own t (t,j) k (.acc ⟨[(S.prog.env t).meet full m],
      .read (.strong .acquire .cta) (.wait (.reached 32)) v⟩)) : H.X.BasePath a b := by
  classical
  rw [meet] at ha hb
  let l := (some t.1.val,Loc.meet t.2.1.val (t.2.2.val/32) full m)
  let A := (Counted.finite H.graph l).toFinset
  have all (a : H.E) : a ∈ A ↔ H.X.Arrival l a := by simp [A]
  have aa : a ∈ A := (all a).mpr ⟨_,_,_,_,_,ha⟩
  have hC := H.counted t.1 t.2.1.val (t.2.2.val/32) full m
  obtain ⟨z,hz,rf,le⟩ := hC.source H.ok all (by decide : 0 < 32) hb
  have inj : Set.InjOn H.laneOf (↑A) := by
    intro e he f hf
    exact H.same_lane ((all _).mp he) ((all _).mp hf)
  have bound := Finset.card_le_univ (A.image H.laneOf)
  rw [Finset.card_image_iff.mpr inj,Fintype.card_fin] at bound
  have eq : insert z (A.filter (H.X.co · z)) = A := by
    apply Finset.eq_of_subset_of_card_le (Finset.insert_subset hz (Finset.filter_subset _ _))
    rw [Finset.card_insert_of_notMem (by simp [H.ok.wf.co_irrefl])]
    exact bound.trans le
  have co : a = z ∨ H.X.co a z := by
    have h : a ∈ insert z (A.filter (H.X.co · z)) := eq.symm ▸ aa
    rcases Finset.mem_insert.mp h with eq|mem
    · exact .inl eq
    · exact .inr (Finset.mem_filter.mp mem).2
  have counted : H.X.CountedFp [l] A := CountedFp.of_word H.ok
    (fun w hw hl => (hC.writes hw hl).imp_right (all w).mpr) fun a ha => by
      obtain ⟨_,_,_,_,u,h⟩ := (all a).mp ha
      exact ⟨_,_,_,_,_,u,h,rfl,fun v => by cases v <;> simp [Upd.eval]⟩
  have ms : H.X.MorallyStrong a b := by
    have same : H.X.ctaOf a = H.X.ctaOf b := by
      rw [H.graph.own_cta ha,H.graph.own_cta hb]
      exact Prod.ext launchEq blockEq
    exact MorallyStrong.of_cta ha hb same rfl rfl
  have atom : H.X.AtomicWith z b := by
    obtain ⟨_,_,_,_,_,he⟩ := (all z).mp hz
    exact AtomicWith.of_obj he hb rfl rfl
  have read : H.X.ReadsFrom z b := .of_lone rf fun _ h => hC.one (H.ok.wf.rf_wf _ _ _ rf).2.2.2 h
  have rel : H.X.RelPattern a a := ⟨by simp [Exec.rel,acc?,ha,Op.rel],.inl rfl⟩
  have acq : H.X.AcqPattern b b := ⟨heads_own hb rfl (by simp [Op.query]),
    by simp [Exec.acq,acc?,hb,Op.acq],.inl rfl⟩
  have ne : a ≠ b := by rintro rfl; rw [ha] at hb; cases hb
  have sw := counted.sync_read H.ok aa hz co read atom ms rel acq ms ne
  exact sw.base (not_restrictedFence_acc ha) (not_restrictedFence_acc hb)

end Lachesis.Dispatch.History
#print axioms Lachesis.Dispatch.History.warp_path
