import Kernels.FA4Backward.Main.ComputeValueMeetAt

/-! # A successful warp wait implies all senders have arrived

Apply the counted-word bound to the matching offers in the prefix.
A receiver need only have passed this one instruction. -/

namespace Lachesis.Backward.Main.Meeting
open Front Setup Script Warp Exec

set_option maxHeartbeats 1500000
set_option maxRecDepth 16384

variable {S : Launches} {D : Setup S} {H : History S}
  {pos : S.Thread → Nat → Nat} {t u : S.Thread} {m pc n : Nat} {q : H.E} {z : Val}
  {f : S.Thread → Nat}

private theorem lane_unique (left : SameWarp t u) {v : S.Thread}
    (right : SameWarp t v)
    (eq : (S.prog.env u).lane = (S.prog.env v).lane) : u = v := by
  have ln := congrArg Fin.val eq
  rw [lane_val,lane_val] at ln
  have wu := left.2.2
  have wv := right.2.2
  exact Setup.thread_ext (left.1.symm.trans right.1) (left.2.1.symm.trans right.2.1)
    (by unfold lane at ln; unfold warp at wu wv; omega)

open Classical in
theorem Scheduled.reached (sched : Scheduled D t m pc f)
    (path : Load.Evidence D H pos)
    (hq : H.X.ev q = .own t (t,pos t (f t)) 1
      (.acc ⟨[(some 1,.meet (block t) (warp t) full m)],
        .read (.strong .acquire .cta) (.wait (.reached 32)) z⟩))
    (same : SameWarp t u) :
    ∃ v, Joined H u (pos u (f u)) m pc v := by
  let l := (some 1,Loc.meet (block t) (warp t) full m)
  let A := (Counted.finite H.graph l).toFinset
  have all (a : H.E) : a ∈ A ↔ H.X.Arrival l a := by simp [A]
  obtain ⟨orig,ha,-,le⟩ := (counted D (.inl path.runs) _ _ _ _).source H.ok all (by decide) hq
  have lt : (A.filter (H.X.co · orig)).card < A.card := by
    apply Finset.card_lt_card
    refine ⟨Finset.filter_subset _ _,fun h => ?_⟩
    exact H.ok.wf.co_irrefl _ (Finset.mem_filter.mp (h ha)).2
  obtain ⟨name,inj,_,named,_⟩ := H.graph
  have one : Set.InjOn (Slots.laneOf H) (↑A) := by
    intro e he g hg eq
    obtain ⟨v,sv,_,lx,nx⟩ := sched.arrival path named ((all _).mp he)
    obtain ⟨w,sw,_,ly,ny⟩ := sched.arrival path named ((all _).mp hg)
    obtain rfl := lane_unique sv sw (lx.symm.trans (eq.trans ly))
    exact inj (nx.trans ny.symm)
  have univ : A.image (Slots.laneOf H) = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_image_iff.mpr one,Fintype.card_fin]
    have bound := Finset.card_le_univ (A.image (Slots.laneOf H))
    rw [Finset.card_image_iff.mpr one,Fintype.card_fin] at bound
    omega
  obtain ⟨e,he,hz⟩ := Finset.mem_image.mp
    (show (S.prog.env u).lane ∈ A.image (Slots.laneOf H) by simp [univ])
  obtain ⟨v,sv,atV,lx,_⟩ := sched.arrival path named ((all _).mp he)
  obtain rfl := lane_unique sv same (lx.symm.trans hz)
  exact atV

theorem Scheduled.here (sched : Scheduled D t m pc f)
    (path : Load.Evidence D H pos)
    (past : H.Present t (pos t n)) (lt : f t < n) :
    ∃ v, Joined H t (pos t (f t)) m pc v := by
  obtain ⟨entry,eq⟩ := sched.each t ⟨rfl,rfl,rfl⟩
  have smaller := (path.emb sched.active).mono lt
  obtain ⟨r,y,hr,form,done⟩ := (path.emb sched.active).prior past smaller entry
  have pass : r.fails = false := done _ rfl
  obtain ⟨o,ins,meet⟩ := Named.point_head (a:=.warpBarrier t pc) (x:=.check pc 0) (t:=t) (m:=y) (r:=r) form.1 rfl
  have seen := Named.present hr (past.before smaller) meet
  have ord := Named.ordinal (path.emb sched.active) seen hr meet
  obtain rfl := eq.symm.trans ord
  obtain ⟨⟨v,rfl⟩,_⟩ := form.1
  have ok := (sync_pass simple_empty).mp pass
  simp only [sync,ok,↓reduceIte,List.append_nil] at hr
  exact ⟨v,hr⟩

theorem Scheduled.crossed (sched : Scheduled D t m pc f)
    (path : Load.Evidence D H pos)
    (past : H.Present t (pos t n)) (lt : f t < n) (same : SameWarp t u) :
    H.Present u (pos u (f u)) ∧
      ∃ a b v w,
        H.X.ev a = .own u (u,pos u (f u)) 0 (.acc ⟨[(some 1,.meet (block t) (warp t) full m)],
          .rmw (.strong (.relaxed,.release) .cta) .rendezvousArrive none v⟩) ∧
        H.X.ev b = .own t (t,pos t (f t)) 1 (.acc ⟨[(some 1,.meet (block t) (warp t) full m)],
          .read (.strong .acquire .cta) (.wait (.reached 32)) w⟩) ∧
        H.X.Obs a b := by
  obtain ⟨_,join⟩ := sched.here path past lt
  obtain ⟨_,b,_,wait⟩ := join.events sched.active path.runs
  have aligned : Aligned H (block t) (warp t) m pc :=
    fun v hv bv wv => ⟨_,sched.reached path wait ⟨sched.active.launch.trans hv.symm,bv.symm,wv.symm⟩⟩
  have hu : Active D u := ⟨same.1.symm.trans sched.active.launch⟩
  obtain ⟨_,other⟩ := sched.reached path wait same
  obtain ⟨a,_,first,_⟩ := other.events hu path.runs
  rw [← same.2.1,← same.2.2] at first
  exact ⟨⟨a,_,_,first⟩,a,b,_,_,first,wait,
    aligned.observed D (.inl path.runs) first wait ⟨same.1.symm,same.2.1.symm,same.2.2.symm⟩⟩

end Lachesis.Backward.Main.Meeting
#print axioms Lachesis.Backward.Main.Meeting.Scheduled.crossed
