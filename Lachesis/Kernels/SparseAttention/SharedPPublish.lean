import Kernels.SparseAttention.SharedPRank
import Kernels.SparseAttention.SharedPTag

/-! # In a completed visit every P store and value issue have adjacent ranks -/

namespace Lachesis.SparseAttention.Memory.Publication
open Front Progress

variable {k : KLaunch} {d : KDecoded} {H : History k d}
    {t : Thread k} {c : Fin k.nctas} {r p I j h l i m n z : Nat}
    {xs : List Tree.Item} {pos : Nat → Nat} {f : Nat → Nat} {wr : H.E}
    {F : Soft.Family k H.runs c r I}

private theorem overlap (hw : wp t / 2 = l/32) (hl : l < 64)
    (site : Soft.Site xs i m (Soft.pSite t f ((l%32)/8)))
    (placed : Tree.Positions (H.runs t) xs pos) {fp : List Loc}
    (ew : H.X.ev wr = .own t (t,pos i) 0 (.acc ⟨fp,.write .weak n⟩))
    {loc : Loc} (hit : H.X.In wr loc) :
    ∃ z, loc = sm t.1 z ∧ 221184 ≤ z ∧ z < 229376 ∧ sm t.1 z ∈ Layout.probs t.1 (l/16) := by
  obtain ⟨item,hi,obs,_⟩ := site
  have hr := placed.hit hi
  obtain ⟨_,j,eq,index⟩ := H.own ew
  cases eq
  have data : Effect none item.recd (Vector t ((l%32)/8) f) := ⟨rfl,m,item.told,item.pick,obs.effect⟩
  rw [own_at hr] at index
  obtain ⟨_,_,_,_,eq⟩ := data
  rw [eq] at index
  obtain ⟨st,hs,hx⟩ := Option.bind_eq_some_iff.mp index
  cases hs
  obtain ⟨⟨ls,num⟩,pair,eq⟩ := List.mem_map.mp (List.mem_of_getElem? hx)
  cases eq
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp (List.of_mem_zip pair).1
  simp only [Exec.In,Exec.fp,ew,Ev.fp] at hit
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hit
  have u4 := List.mem_range.mp hu
  have v4 := List.mem_range.mp hv
  let a := 8*(l/8%2)+2*u+v/2
  have ha : a < 16 := by unfold a;omega
  have eq : Soft.prob t (l%32/8)+u*4+v =
      Layout.p (t.2.val%64) (16*(l/16)+a) (v%2) := by
    unfold Soft.prob Layout.p a
    omega
  rw [eq]
  obtain ⟨lo,hi⟩ := Layout.p_range (h := t.2.val%64) (j := 16*(l/16)+a)
    (y := v%2) (by omega) (by omega) (by omega)
  refine ⟨_,rfl,lo,hi,?_⟩
  exact List.mem_flatMap.mpr ⟨_,List.mem_range.mpr (show t.2.val%64 < 64 by omega),
    List.mem_flatMap.mpr ⟨a,List.mem_range.mpr ha,List.mem_map.mpr
      ⟨v%2,List.mem_range.mpr (by omega),rfl⟩⟩⟩

theorem publish (O : Order H) (v : Visit k c 0 0 (tasks k H.runs c) r p I)
    (stamp : F.Stamped H.AtTick) (W : Mma.VisitWitness H c r p I) :
    ∀ j < tiles k r, ∀ u < 2, ∀ h < 64, ∀ l < 64,
    Mma.FromP H.X (Layout.Between H.X) ((W.events.values j u (l/16)).event 0)
      (F.thread (l/32) h) (((F.lane (l/32) h).stage j).send.pos
        (Soft.oldPV j+1+(l%32)/8)) := by
  intro j hj u hu h hh l hl wr fp N ew
  have hb : l/32 < 2 := by omega
  have hi : l/16 < 4 := by omega
  have step := (F.valid _ hb _ hh).steps _ hj
  have tags := (stamp _ hb _ hh).steps _ hj
  have warp := F.warp hb hh
  have prod := W.events.pv _ hj _ hu _ hi
  have rd := prod.a
  change H.X.ev _ = .unit _ ⟨_,.read .weak (.feed .src) _⟩ at rd
  apply Mma.between
  intro loc hit
  obtain ⟨z,rfl,low,high,inside⟩ := overlap (t := F.thread (l/32) h) (by omega) hl
    (step.handoff.publish _ (by omega)) step.send ew hit
  let R := ranked (c := (F.thread (l/32) h).1) O low high
  refine R.last (i := 2*(I+j)) (j := 2*(I+j)+1) ?_ ?_
    (by simp [Exec.Writes,Exec.acc?,rd,Op.writes]) R.adjacent
  · refine sender O.clock (by omega) (by rw [F.block _ hb _ hh]; exact v) hj
      (Mma.tagged tags.1 step.sites.doneMask rfl)
      (Mma.tagged tags.2 step.handoff.arrive rfl) ?_
      (step.send.mono (by omega)) ew hit low high
    have after := step.joined
    unfold Soft.Segment.start Soft.Segment.stop at after
    obtain ⟨_,hpos,_⟩ := step.sites.doneMask
    have past := step.body.mono (List.getElem?_eq_some_iff.mp hpos).1
    rw [← after] at past
    exact past.trans (step.send.mono (by omega))
  · refine receiver O.clock ⟨Mma.warp H c,Mma.electedThread H c⟩ v hj
      (Mma.tagged W.stamp (W.issue.valueWait hj) rfl)
      (Mma.tagged W.stamp (W.issue.valueCommit hj) rfl)
      ?_ ?_ prod.head rd ?_ low high
    · rw [W.events.pvIndex _ hj _ hu _ hi]
      exact W.issue.placed.mono (by unfold Mma.pvAt;omega)
    · rw [W.events.pvIndex _ hj _ hu _ hi]
      exact W.issue.placed.mono (by unfold Mma.pvAt;omega)
    · rw [Exec.In,Exec.fp,rd]
      rw [F.block _ hb _ hh] at inside ⊢
      exact inside

end Lachesis.SparseAttention.Memory.Publication
#print axioms Lachesis.SparseAttention.Memory.Publication.publish
