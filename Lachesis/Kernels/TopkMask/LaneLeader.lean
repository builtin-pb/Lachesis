import Kernels.TopkMask.Gather

/-! # A leader at or beyond a signal has made the preceding mark

A leader at a rendezvous may have exactly the same clock as the
pending poll. The rendezvous's own clock tick places the mark first.
At another poll the order of the signal slots orders the marks.
-/

namespace Lachesis.TopkMask.History.Trace
open Front Exec Lane
set_option Elab.async false
variable {S : Launches} {H : History S} {t : S.Thread} {T : H.Trace t}
    {i j u v k : Nat} {e : H.E} {x : Ev (Option Nat × Loc)}

theorem mark_completed (F : T.Finish) (all : H.Present t) (full : T.path.count = T.seq.full.length)
    (lead : t.2.2.val = 0) (live : i < T.seq.count)
    (valid : u < Sites.signals S.launches[t.1].ℓ (t.2.1.val/3) i) :
    ∃ a : Post T i u, ∃ f, a.Marked f := by
  have read := T.reset_get F.read_get
  have seen : T.seq.endPos+F.flagPos < T.path.count := by
    rw [full]
    exact (List.getElem?_eq_some_iff.mp read).1
  obtain ⟨z,hz⟩ := all (T.ownAt_of seen read (k := 0) (l := 0)
    (x := .acc ⟨Reset.flag t,.read .weak .ret (F.reply.1.own 0)⟩) rfl)
  have known := T.before_reset hz seen
  have prior : T.Knows (i+1) := fun j hj => known j (by omega)
  obtain ⟨a⟩ := prior.post lead live valid
  have := a.precedes known
  obtain ⟨f,hf,_⟩ := a.mark_before hz seen (by omega)
  exact ⟨a,f,hf⟩

theorem mark_at_meet (T : H.Trace t) (he : H.X.ev e = .own t (t,j) k x)
    (post : Posted H.runs t j) (lead : t.2.2.val = 0) (live : i < T.seq.count)
    (valid : u < Sites.signals S.launches[t.1].ℓ (t.2.1.val/3) i)
    (le : Sites.slot S.launches[t.1].ℓ (t.2.1.val/3) i u ≤ count (H.runs t) j) :
    ∃ a : Post T i u, ∃ f, a.Marked f := by
  have kn := T.knows_meet he post live ((Nat.le_add_right _ _).trans le)
  obtain ⟨a⟩ := kn.post lead live valid
  exact ⟨a,a.mark_prior_meet he post le⟩

theorem Post.mark_at_poll (b : Post T j v)
    (he : H.X.ev e = .own t (t,T.path.pos (b.index+2)) 0 x)
    (live : i < T.seq.count) (valid : u < Sites.signals S.launches[t.1].ℓ (t.2.1.val/3) i)
    (le : Sites.slot S.launches[t.1].ℓ (t.2.1.val/3) i u ≤
        count (H.runs t) (T.path.pos (b.index+2))) :
    ∃ a : Post T i u, ∃ f, a.Marked f := by
  have seen := (b.test_at he).1
  rw [T.counted seen he,b.third_clock] at le
  have weak : Sites.phase S.launches[t.1].ℓ (t.2.1.val/3) i + u ≤
      Sites.phase S.launches[t.1].ℓ (t.2.1.val/3) j + v := by
    by_contra! gt
    exact le.not_gt (Sites.slot_order (T.seq.valid_at b.live) b.valid valid gt)
  have ij : i ≤ j := by
    by_contra! lt
    have := Sites.phase_across b.valid lt
    omega
  have kn : T.Knows (i+1) := fun n hn => b.known n (by omega)
  obtain ⟨a⟩ := kn.post b.lead live valid
  have before : a.index+1 < b.index+2 := by
    rcases weak.eq_or_lt with eq|lt
    · rw [a.unique b eq]; omega
    · have := a.earlier b lt
      omega
  obtain ⟨f,hf,_⟩ := a.mark_before he seen before
  exact ⟨a,f,hf⟩

end Lachesis.TopkMask.History.Trace
#print axioms Lachesis.TopkMask.History.Trace.mark_completed
#print axioms Lachesis.TopkMask.History.Trace.Post.mark_at_poll
