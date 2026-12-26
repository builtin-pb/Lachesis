import Kernels.TopkMask.FixedSites
import Kernels.TopkMask.LaneTagged
import Kernels.TopkMask.RadixTagged
import Kernels.TopkMask.Schedule

/-! # Alignment of all meetings, up to an arbitrary issued action -/

namespace Lachesis.TopkMask
open Front Lane

variable {S : Launches} {t : S.Thread} {i r m : Nat} {a : Turn} {f : Nat → Nat}

theorem stage_quiet {o : Replies} :
    Tagged t f (Stage.script t r Script.finish m o) := by
  intro pc z k j x h hx hs
  obtain ⟨_,get⟩ := List.mem_iff_getElem?.mp h
  obtain ⟨_,_,_,⟨_,_,_,rfl⟩|⟨_,_,_,_,_,rfl⟩⟩ := Stage.classify get hx <;>
    simp [Special] at hs

theorem copy_quiet {o : Replies} :
    Tagged t f (Copy.script t r Script.finish m o) := by
  rw [Copy.records]
  simp only [Script.finish,List.append_nil]
  apply Tagged.flatMap
  intro j _
  exact Quiet.reads.cons Quiet.writes.tagged

theorem Turn.Selected.tagged (h : a.Selected t i r)
    (sites : ∀ n < 111, f (a.meets+n) = Sites.selectPC n) : Tagged t f a.actions := by
  obtain ⟨o,first,passes,last,start,hp,mask,eq⟩ := h
  rw [eq]
  refine Tagged.append (Tagged.append (Tagged.append stage_quiet ?_) ?_) ?_
  · exact start.tagged (sites 0 (by decide)) (sites 1 (by decide))
      (sites 2 (by decide)) (sites 3 (by decide))
  · apply Tagged.flatMap
    intro d hd
    have hd := List.mem_range.mp hd
    apply (hp d hd).tagged
    intro b hb
    rw [show a.meets + 4 + 25*d + b = a.meets + (4+25*d+b) by omega,
      sites _ (by omega), Sites.scan_pc d b hd hb]
  · refine mask.tagged (sites 104 (by decide)) ?_ (sites 110 (by decide))
    intro j hj
    rw [show a.meets+104+1+j = a.meets+(104+1+j) by omega,sites _ (by omega),
      Sites.shuffle_pc j hj]

theorem Turn.Copied.tagged (h : a.Copied t i r)
    (first : f a.meets = Site.copyWait) (last : f (a.meets+1) = Site.copyClear) :
    Tagged t f a.actions := by
  obtain ⟨o,_,exit,h⟩ := h
  rw [h]
  exact Tagged.append copy_quiet (exit.tagged first last)

namespace History.Trace
variable {H : History S} (T : H.Trace t)

theorem tagged_turn (hi : i < T.seq.count)
    (limits : ∀ j ≤ i, (T.seq.atRow j).limit = .num (k S.launches[t.1].ℓ (assigned t j))) :
    Tagged t (Sites.sites t) (T.seq.atRow i).actions := by
  let l := S.launches[t.1].ℓ
  let g := t.2.1.val/3
  have hv := (T.value hi (limits i le_rfl)).2
  have hm := (T.counters (Nat.le_of_lt hi) (fun j hj => limits j hj.le)).2
  have hl : row l g i < rows l := T.seq.valid_at hi
  have site (n : Nat) (hn : n < Sites.width l g i) :
      Sites.sites t ((T.seq.atRow i).meets+n) = Sites.localPC l g i n := by
    rw [hm]
    exact Sites.at_turn l g i n hn
  have h := T.seq.turn hi
  unfold Turn.Correct at h
  change (T.seq.atRow i).ordinary t = Sites.ordinary l g i at hv
  rw [hv] at h
  split at h
  · rename_i yes
    apply h.tagged
    intro n hn
    rw [site n (by simpa only [Sites.width, hl, yes, ↓reduceIte] using hn),
      Sites.localPC,ite_eq_left hl,ite_eq_left yes]
  · rename_i no
    have copy (n : Nat) (hn : n < 2) :
        Sites.sites t ((T.seq.atRow i).meets+n) = Site.copyWait+n := by
      rw [site n (by rw [Sites.width,ite_eq_left hl,ite_eq_right no]; exact hn),
        Sites.localPC,ite_eq_left hl,ite_eq_right no]
    intro _ _ _ _ _
    exact h.tagged (copy 0 (by decide)) (copy 1 (by decide))

theorem tagged_exit
    (limits : ∀ j < T.seq.count, (T.seq.atRow j).limit = .num (k S.launches[t.1].ℓ (assigned t j))) :
    Tagged t (Sites.sites t) T.seq.done := by
  let l := S.launches[t.1].ℓ
  let g := t.2.1.val/3
  have hv : ¬row l g T.seq.count < rows l :=
    fun h => Nat.lt_irrefl _ ((T.seq.valid_iff _).mpr h)
  have hm := (T.counters le_rfl limits).2
  have site (n : Nat) (hn : n < 3) :
      Sites.sites t ((T.seq.atRow T.seq.count).meets+n) =
        [Site.last,Site.flag,Site.cleared][n]?.getD 0 := by
    have lt : n < Sites.width l g T.seq.count := by rw [Sites.width,ite_eq_right hv]; exact hn
    rw [hm]
    exact (Sites.at_turn l g _ _ lt).trans (by rw [Sites.localPC,ite_eq_right hv])
  intro _ _ _ _ _
  exact T.seq.finish.tagged (site 0 (by decide)) (site 1 (by decide)) (site 2 (by decide))

end History.Trace
end Lachesis.TopkMask
#print axioms Lachesis.TopkMask.History.Trace.tagged_turn
#print axioms Lachesis.TopkMask.History.Trace.tagged_exit
