import Kernels.FA4Backward.Main.ComputeValueMeeting
import Kernels.FA4Backward.Main.ComputeValueRelay
import Kernels.FA4Backward.Main.Publish

/-! # The warp wait observes every lane, including the issuer itself

Count the arrivals through the read's source and use the injectivity
of the lane map on the whole word. -/

namespace Lachesis.Backward.Main.Meeting
open Front Setup Exec Script Warp

set_option maxHeartbeats 1400000
set_option maxRecDepth 12288

variable {S : Launches} {D : Setup S} {H : History S} {t u : S.Thread}
  {m pc i j c w k d : Nat} {v z : Val} {a q f g : H.E}

open Classical in
theorem Aligned.observed (aligned : Aligned H c w m pc) (D : Setup S) (ok : H.Sound)
    (ha : H.X.ev a = .own t (t,i) 0 (.acc ⟨[(some 1,.meet c w full m)],
      .rmw (.strong (.relaxed,.release) .cta) .rendezvousArrive none v⟩))
    (hq : H.X.ev q = .own u (u,j) 1 (.acc ⟨[(some 1,.meet c w full m)],
      .read (.strong .acquire .cta) (.wait (.reached 32)) z⟩))
    (same : SameWarp t u) : H.X.Obs a q := by
  let l : Place := (some 1,.meet c w full m)
  let A := (Counted.finite H.graph l).toFinset
  have all (e : H.E) : e ∈ A ↔ H.X.Arrival l e := by simp [A]
  have count := counted D ok c w full m
  have one : a ∈ A := (all _).mpr ⟨_,_,_,_,_,ha⟩
  obtain ⟨b,hb,rf,le⟩ := count.source H.ok all (by decide) hq
  have inj : Set.InjOn (Slots.laneOf H) (↑A) :=
    fun _ he _ hf => aligned.same D ((all _).mp he) ((all _).mp hf)
  have bound := Finset.card_le_univ (A.image (Slots.laneOf H))
  rw [Finset.card_image_iff.mpr inj,Fintype.card_fin] at bound
  let B := A.filter (H.X.co · b)
  have absent : b ∉ B := fun hb' => H.ok.wf.co_irrefl b (Finset.mem_filter.mp hb').2
  have eq : A = insert b B := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · exact Finset.insert_subset hb (Finset.filter_subset _ _)
    rw [Finset.card_insert_of_notMem absent]
    exact bound.trans le
  have member : a ∈ insert b B := eq ▸ one
  have prior : a = b ∨ H.X.co a b := by
    rcases Finset.mem_insert.mp member with he | he
    · exact .inl he
    exact .inr (Finset.mem_filter.mp he).2
  have pair : H.X.ctaOf a = H.X.ctaOf q := by
    obtain ⟨_,_,_,_,_,ctas,_⟩ := H.graph
    rw [ctaOf_own ha,ctaOf_own hq,ctas]
    exact Prod.ext same.1 same.2.1
  refine .inr ⟨?_,MorallyStrong.of_cta ha hq pair rfl rfl⟩
  have arr : H.X.CountedFp [l] A := CountedFp.of_word H.ok
    (fun x hx hl => (count.writes hx hl).imp_right (all x).mpr) fun e he => by
      obtain ⟨_,_,_,_,u,ev⟩ := (all e).mp he
      exact ⟨_,_,_,_,_,u,ev,rfl,fun v => by cases v <;> simp [Upd.eval]⟩
  have endpt : H.X.ReadsFrom b q ∧ H.X.AtomicWith b q := by
    obtain ⟨_,_,_,_,_,ev⟩ := (all b).mp hb
    exact ⟨.of_lone rf (fun _ => count.one (H.ok.wf.rf_wf _ _ _ rf).2.2.2),
      AtomicWith.of_obj ev hq rfl rfl⟩
  rcases prior with rfl | p
  · exact .single endpt
  exact .tail (arr.chain H.ok a one b hb p) endpt

variable {x y : Told}

theorem Joined.events (ht : Joined H t i m pc x) (h : Active D t)
    (all : S.prog.Executes H.runs H.X) :
    ∃ a q, H.X.ev a = .own t (t,i) 0 (.acc ⟨[(some 1,.meet (block t) (warp t) full m)],
      .rmw (.strong (.relaxed,.release) .cta) .rendezvousArrive none (x.own 0)⟩) ∧
      H.X.ev q = .own t (t,i) 1 (.acc ⟨[(some 1,.meet (block t) (warp t) full m)],
      .read (.strong .acquire .cta) (.wait (.reached 32)) (x.own 1)⟩) := by
  unfold Joined at ht
  have me : (S.prog.env t).meet full m = (some 1,.meet (block t) (warp t) full m) := by
    rw [Slots.slot_eq,h.launch]
  have hw := History.full_peers (t:=t) (by rw [h.threads])
  have ha := all.own_event (t:=t) (i:=i) (k:=0) (j:=1)
    (x:=.acc ⟨[(S.prog.env t).meet full m],
      .rmw (.strong (.relaxed,.release) .cta) .rendezvousArrive none (x.own 0)⟩)
    (by rw [ownAt,ht]; rfl)
  rw [me] at ha
  obtain ⟨a,ha⟩ := ha
  have hq := all.own_event (t:=t) (i:=i) (k:=1) (j:=0)
    (x:=.acc ⟨[(S.prog.env t).meet full m],
      .read (.strong .acquire .cta) (.wait (.reached 32)) (x.own 1)⟩)
    (by rw [ownAt,ht,← hw]; rfl)
  rw [me] at hq
  obtain ⟨q,hq⟩ := hq
  exact ⟨a,q,ha,hq⟩

theorem Aligned.relay (aligned : Aligned H (block t) (warp t) m pc)
    (h : Active D t) (hu : Active D u) (all : S.prog.Executes H.runs H.X) (ok : H.Sound)
    (same : SameWarp t u) (ht : Joined H t i m pc x) (hv : Joined H u j m pc y)
    (first : H.X.ev f = .own t (t,k) 0 (.fence .tcBefore))
    (last : H.X.ev g = .own u (u,d) 0 (.fence .tcAfter))
    (ki : k < i) (jd : j < d) : RelayAt H f g := by
  obtain ⟨a,_,ha,_⟩ := ht.events h all
  obtain ⟨_,q,_,hq⟩ := hv.events hu all
  rw [← same.2.1,← same.2.2] at hq
  exact ⟨a,q,H.po first ha (.inl ki),aligned.observed D ok ha hq same,
    by simp [blocks,acc?,hq,Op.blocks], H.po hq last (.inl jd)⟩

end Lachesis.Backward.Main.Meeting
#print axioms Lachesis.Backward.Main.Meeting.Aligned.relay
