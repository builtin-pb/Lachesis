import Kernels.AllReduce.Ring.Word

/-!
# Which call supplied the word?

First bound the age of a nonempty word without assuming any bound on
rank drift. Apply that result to the previous norm on the sender. This
puts both an old poll and the following clear before the next send in
execution precedence. The clear is an atomic minimum, so if it came too
late in coherence it would have read a send that waits for it.
-/

namespace Lachesis.AllReduce.Word
open Exec

variable {I : Ids} {E : Type} {W : Word I.Loc E} {X : Exec I E}

namespace Good
variable (g : W.Good X) (h : X.Admitted) {i j k : Nat} {p q c d r s w : E}
include g h

/-- Observation, followed by the order from a poll to a later clear
at the same address, puts the poll's source before the clear. -/
private theorem observed (hp : W.push i p) (hc : W.clear j c) (ij : i < j)
    (hr : W.read i r) (hq : W.push k q) (ik : i ≤ k) (src : X.ReadsFrom q r) :
    X.co p c := by
  have obs : X.Obs q r := .inl (.single ⟨src,
    g.strong _ _ ⟨k, .inl (.inl hq)⟩ ⟨i, .inr hr⟩⟩)
  have cause : X.Cause q c := .inr (.inl ⟨r, obs, g.read_clear _ _ _ _ hr hc ij⟩)
  have qc := h.co_of_cause (g.pushes _ _ hq).1 (g.clears _ _ hc).1
    (g.overlap (.inl hq) (.inr hc)) (g.apart hq hc) cause
  rcases ik.eq_or_lt with eq | lt
  · subst k
    rwa [g.push_once _ _ _ hp hq]
  · exact h.wf.co_trans _ _ _ (g.co_push h hp hq lt) qc (g.overlap (.inl hp) (.inr hc))

/-- **No stale payload.** Each older send has a clear in the following
call, behind a successful poll by the owner. Apply induction to that
poll even if several intervening calls skipped the word. -/
theorem lower (hr : W.read i r) (full : X.rv r ≠ .num (2^31)) :
    ∃ j p, i ≤ j ∧ W.push j p ∧ X.ReadsFrom p r ∧ X.rv r = X.wv p := by
  induction i using Nat.strong_induction_on generalizing r with
  | ind i ih =>
    obtain ⟨j,p,hp,src,value⟩ := g.source h hr full
    refine ⟨j,p,?_,hp,src,value⟩
    by_contra! ji
    obtain ⟨c,hc⟩ := g.cleaned _ _ _ _ hp hr ji
    obtain ⟨s,hs,yes⟩ := g.used _ _ _ _ hp hc (Nat.lt_succ_self j)
    obtain ⟨k,q,jk,hq,from_q,-⟩ := ih j ji hs yes
    have pc := g.observed h hp hc (Nat.lt_succ_self j) hs hq jk from_q
    have earlier : j+1 < i := by
      have := (g.fill _ _ (.inl hp)).trans (g.fill _ _ (.inr hr)).symm
      omega
    obtain ⟨l,rf⟩ := src.1
    have cl := g.hit (.inr hc) (l := l) (by
      have at_r := (h.wf.rf_wf p l r rf).2.2.2
      rwa [In, (g.reads _ _ hr).2.2] at at_r)
    exact h.cohCause r c (.inr (.inr ⟨p, l, rf, cl,
      fun e => (g.reads _ _ hr).2.1 (e.symm ▸ (g.clears _ _ hc).1), pc⟩))
      (g.clear_read _ _ _ _ hc hr earlier)

theorem push_clear (hp : W.push i p) (hc : W.clear j c) (ij : i < j) : X.co p c := by
  obtain ⟨r,hr,full⟩ := g.used _ _ _ _ hp hc ij
  obtain ⟨k,q,ik,hq,src,-⟩ := g.lower h hr full
  exact g.observed h hp hc ij hr hq ik src

/-- The previous norm consumed a word from this rank, and its source
is at least that recent. Both outside edges here are through local
launch waits. There is no assumed dependence on registers. -/
theorem via_norm (hr : W.read i r) (full : X.rv r ≠ .num (2^31))
    {x y : E} (left : ∀ k q, i ≤ k → W.push k q → X.Before x q) (right : X.Before r y) :
    X.Before x y := by
  obtain ⟨k,q,ik,hq,⟨rf,-⟩,-⟩ := g.lower h hr full
  exact (left _ _ ik hq).trans (.head (.inr (.inr rf)) right)

end Good

/-- To bound rank drift, for each push and each earlier owner action,
supply just one test from the preceding norm on the sender. -/
theorem drift (h : X.Admitted)
    (sample : ∀ i j e p, W.read i e ∨ W.clear i e → W.push j p → i+2 ≤ j →
      ∃ V : Word I.Loc E, ∃ r, V.Good X ∧ V.read (j-1) r ∧ X.rv r ≠ .num (2^31) ∧
        X.Before r p ∧ ∀ k q, i < k → V.push k q → X.Before e q) :
    W.Drift X := by
  intro i j e p he hp ij
  obtain ⟨_,_,v,hr,full,after,before⟩ := sample _ _ _ _ he hp ij
  exact v.via_norm h hr full (fun k q jk => before k q (by omega)) after

namespace Good
variable (g : W.Good X) (h : X.Admitted) (t : W.Drift X)
    {i j k : Nat} {p q c d r s w : E}

include g h t

theorem no_future (hr : W.read i r) (hp : W.push j p) (ij : i < j)
    {l : I.Loc} (rf : X.rf p l r) : False := by
  have := (g.fill _ _ (.inr hr)).trans (g.fill _ _ (.inl hp)).symm
  exact h.time.2 p l r rf (t _ _ _ _ (.inl hr) hp (by omega))

/-- **Every nonempty word is the payload from this call.** -/
theorem payload (hr : W.read i r) (full : X.rv r ≠ .num (2^31)) :
    ∃ p, W.push i p ∧ X.ReadsFrom p r ∧ X.rv r = X.wv p := by
  obtain ⟨j,p,ij,hp,src,value⟩ := g.lower h hr full
  rcases ij.eq_or_lt with rfl | lt
  · exact ⟨p,hp,src,value⟩
  obtain ⟨_,rf⟩ := src.1
  exact (g.no_future h t hr hp lt rf).elim

/-- **No lost push.** If an earlier clear followed the push in coherence,
consider the source of the clear's atomic read. An earlier clear as source
is excluded by induction on the clearing call. A push as source would have
to come from at least this late a call and would precede itself in time. -/
theorem clear_push (hc : W.clear i c) (hp : W.push j p) (ij : i < j) : X.co c p := by
  induction i using Nat.strong_induction_on generalizing c with
  | ind i ih =>
    obtain ⟨wc,rc,fc,-⟩ := g.clears _ _ hc
    obtain ⟨wp,np,-⟩ := g.pushes _ _ hp
    refine (h.wf.co_total c p wc wp (g.overlap (.inr hc) (.inl hp))
      (g.apart hp hc).symm).resolve_right fun pc => ?_
    obtain ⟨l,hl⟩ := g.some_byte
    obtain ⟨w,rf⟩ := h.wf.rf_total c l rc (by rwa [In,fc])
    obtain ⟨ww,-,wl,-⟩ := h.wf.rf_wf _ _ _ rf
    have none := h.atomic rf
      (g.strong _ _ ⟨_,.inl (.inr hc)⟩ ⟨_,.inl (.inl hp)⟩).atomic (.inl pc)
    have ni : ¬X.IsInit w := fun init => none (h.wf.co_init _ _ init wp
      ⟨l, wl, g.hit (.inl hp) hl⟩ (fun e => np (e ▸ init)))
    obtain ⟨k,hw⟩ := g.writes _ _ hl ww wl ni
    rcases hw with hq | hd
    · have kj : j ≤ k := le_of_not_gt fun lt => none (g.co_push h hq hp lt)
      have := g.fill _ _ (.inl hp)
      have := g.erase _ _ hc
      exact h.time.2 _ _ _ rf (t _ _ _ _ (.inr hc) hq (by omega))
    · have wc' := h.rmwAfterSource _ _ _ rf wc
      rcases lt_trichotomy k i with ki | rfl | ik
      · exact none (ih k ki hd (ki.trans ij))
      · exact h.wf.co_irrefl c (g.clear_once _ _ _ hd hc ▸ wc')
      · exact h.co_cycle wc' (g.co_clear h hc hd ik)

/-- The two linear orders of writes and clears now merge by call. -/
theorem order (ha : W.Store i p) (hb : W.Store j q) (ij : i < j) : X.co p q := by
  rcases ha with hp | hc <;> rcases hb with hq | hd
  · exact g.co_push h hp hq ij
  · exact g.push_clear h hp hd ij
  · exact g.clear_push h t hc hq ij
  · exact g.co_clear h hc hd ij

end Good
end Lachesis.AllReduce.Word
