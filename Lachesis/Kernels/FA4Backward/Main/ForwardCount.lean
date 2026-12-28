import Kernels.FA4Backward.Main.ForwardLane

/-! # A returned vote sees the entire warp in the done restriction

The source of the wait has 31 predecessors or more. Injectivity of
ordinary arrivals by lane bounds that number by 31, so every lane
already has the corresponding meeting in the restricted history. -/

namespace Lachesis.Backward.Main.Forward
open Front Setup Script Exec Named Warp

set_option maxRecDepth 12288
set_option maxHeartbeats 1400000

variable {S : Launches} {D : Setup S} {σ : Stall S} {t u : S.Thread}
  {pos : S.Thread → Nat → Nat} {i j k : Nat} {p : Point} {a : Act}

variable (emb : ∀ t, Active D t →
    (schedule (actions D) (finish D) t).Embedding σ.H t (actions D t) (pos t))

open private Meeting.clean from Kernels.FA4Backward.Main.MeetingSafePass in
include emb in
theorem returned (h : Active D t) (ha : (actions D t)[i]? = some a)
    (hp : point a = some p) (hx : Named.line p ≠ 761)
    (pe : σ.H.Present t (pos t j)) (lt : i < j) :
    ∃ e d s v, σ.H.X.ev e = .own t (t,pos t i) d
      (.acc ⟨[(some 1,.meet (block t) (warp t) full (slot D t i))],
        .read s (.wait (.reached 32)) v⟩) := by
  have path := emb t h
  obtain ⟨r,m,hr,sh,_⟩ := path.prior pe (path.mono lt) ha
  have cov := pe.before (path.mono lt)
  obtain ⟨_,_,met⟩ := point_head sh.1 hp
  have eq := ordinal path (Named.present hr cov met) hr met
  subst m
  obtain ⟨d,_,wait⟩ := Ordinary.of_point h
    (Named.Site.all D _ _ (List.mem_of_getElem? ha)) hp hx sh.1
  obtain ⟨s,v,hit⟩ := wait (Meeting.clean (σ:=σ) hr cov)
  have hw := History.full_peers (t:=t) (by rw [h.threads])
  obtain ⟨e,he⟩ := cov (j:=0) (k:=d+1)
    (y:=.acc ⟨[(S.prog.env t).meet full (slot D t i)],
      .read s (.wait (.reached ((S.prog.env t).peers full))) v⟩)
    (by rw [ownAt,hr,Option.bind_some,hit])
  rw [Slots.slot_eq,h.launch,hw] at he
  exact ⟨e,_,_,_,he⟩

open Classical in
include emb in
theorem saw_all (h : Active D t) (ha : (actions D t)[i]? = some a)
    (hp : point a = some p) (hx : Named.line p ≠ 761)
    (pe : σ.H.Present t (pos t j)) (lt : i < j) (same : SameWarp t u) :
    ∃ k b, (actions D u)[k]? = some b ∧ point b = some p ∧
      slot D u k = slot D t i ∧ σ.H.Present u (pos u k) := by
  let l : Place := (some 1,.meet (block t) (warp t) full (slot D t i))
  let A := (Counted.finite σ.H.graph l).toFinset
  have all (e : σ.H.E) : e ∈ A ↔ σ.H.X.Arrival l e := by simp [A]
  have cnt := Meeting.counted D σ.sound (block t) (warp t) full (slot D t i)
  obtain ⟨q,d,s,v,hq⟩ := returned emb h ha hp hx pe lt
  obtain ⟨b,hb,_,le⟩ := cnt.source σ.H.ok all (by decide) hq
  have inj : Set.InjOn (Slots.laneOf σ.H) (↑A) :=
    fun _ he _ hf => one_lane emb h ha hp hx ((all _).mp he) ((all _).mp hf)
  let B := A.filter (σ.H.X.co · b)
  have absent : b ∉ B := fun hit => σ.H.ok.wf.co_irrefl b (Finset.mem_filter.mp hit).2
  have size : 32 ≤ A.card := by
    have cap : insert b B ⊆ A := Finset.insert_subset hb (Finset.filter_subset _ _)
    apply le_trans _ (Finset.card_le_card cap)
    rw [Finset.card_insert_of_notMem absent]
    exact le
  have eq : A.image (Slots.laneOf σ.H) = Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    rw [Finset.card_image_iff.mpr inj,Finset.card_univ,Fintype.card_fin]
    exact size
  have found : (S.prog.env u).lane ∈ A.image (Slots.laneOf σ.H) := by simp [eq]
  obtain ⟨e,he,line⟩ := Finset.mem_image.mp found
  obtain ⟨_,_,_,named,_⟩ := σ.H.graph
  obtain ⟨z,n,_,hz,ez,ord,pres,⟨x,hx,xp⟩,_⟩ :=
    footprint emb h ha hp hx named ((all _).mp he)
  have ln := congrArg Fin.val (ez.symm.trans line)
  rw [lane_val,lane_val] at ln
  have uz := hz.2.2
  have uu := same.2.2
  obtain rfl : z = u := Setup.thread_ext (hz.1.symm.trans same.1) (hz.2.1.symm.trans same.2.1)
    (by unfold lane at ln; unfold warp at uz uu; omega)
  exact ⟨_,_,hx,xp,ord,pres⟩

end Lachesis.Backward.Main.Forward
#print axioms Lachesis.Backward.Main.Forward.saw_all
