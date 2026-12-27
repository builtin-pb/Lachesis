import Kernels.AllReduce.Ring.Order

/-! # Reloads and the last value of a word -/

namespace Lachesis.AllReduce.Word
open Exec

variable {I : Ids} {E : Type} {W : Word I.Loc E} {X : Exec I E}

/-- The slots use one generic proxy and a common four-byte footprint.
Only two accesses by the very same thread need equality of addresses,
by D-VA. -/
theorem strong_of_sys
    (use : ∀ x, W.Use x → X.fp x = W.fp ∧ X.scope? x = some .sys ∧ X.proxy x = .generic)
    (same : ∀ a b, W.Use a → W.Use b → X.thOf a = X.thOf b → X.address a = X.address b)
    (a b : E) (ha : W.Use a) (hb : W.Use b) : X.MorallyStrong a b := by
  obtain ⟨fa,sa,ga⟩ := use _ ha
  obtain ⟨fb,sb,gb⟩ := use _ hb
  refine ⟨.inr ⟨by simp [ScopeIncludes,sa], by simp [ScopeIncludes,sb]⟩,
    ga.trans gb.symm, fun _ _ => ⟨fun l => by rw [In,In,fa,fb], ?_⟩⟩
  by_cases h : X.thOf a = X.thOf b
  · exact .inl (same _ _ ha hb h)
  · exact .inr ⟨h,sa,sb⟩

namespace Good
variable (g : W.Good X) (h : X.Admitted) (t : W.Drift X)
    {i j : Nat} {p q c r s w : E}

include g

theorem diff (hp : W.push i p) (hc : W.clear j c) : i ≠ j := by
  have := g.fill _ _ (.inl hp)
  have := g.erase _ _ hc
  omega

theorem once (hp : W.Store i p) (hq : W.Store i q) : p = q := by
  rcases hp with hp | hc <;> rcases hq with hq | hd
  · exact g.push_once _ _ _ hp hq
  · exact (g.diff hp hd rfl).elim
  · exact (g.diff hq hc rfl).elim
  · exact g.clear_once _ _ _ hc hd

include h

/-- A read after observing a payload cannot return a byte from a store
earlier in coherence. The three steps are reads-from, program order and
from-read. This uses no causality between the peer and the reader. -/
private theorem no_regress (hp : W.push i p) (hr : W.read i r) (hs : W.read i s)
    (src : X.ReadsFrom p r) (po : X.po r s) {l : I.Loc} (rf : X.rf w l s) : ¬X.co w p := by
  intro co
  have hl := (h.wf.rf_wf _ _ _ rf).2.2.2
  rw [In, (g.reads _ _ hs).2.2] at hl
  have sp : s ≠ p := fun e => (g.reads _ _ hs).2.1 (e.symm ▸ (g.pushes _ _ hp).1)
  have fr : X.Com s p := .inr (.inr ⟨w,l,rf,g.hit (.inl hp) hl,sp,co⟩)
  exact h.scPerLoc {e | W.Use e} (fun a b => (g.strong _ _ a.property b.property).atomic)
    ⟨p,i,.inl (.inl hp)⟩ (.tail (b := ⟨s,i,.inr hs⟩)
      (.tail (b := ⟨r,i,.inr hr⟩) (.single (.inr (.inl src.1))) (.inl po)) (.inr fr))

include t

/-- **A full word stays full through every subsequent reload.** -/
theorem reload (hr : W.read i r) (hs : W.read i s) (full : X.rv r ≠ .num (2^31))
    (po : X.po r s) :
    ∃ p, W.push i p ∧ X.ReadsFrom p r ∧ X.ReadsFrom p s ∧ X.rv r = X.wv p ∧ X.rv s = X.wv p := by
  obtain ⟨p,hp,src,value⟩ := g.payload h t hr full
  obtain ⟨l,hl⟩ := g.some_byte
  obtain ⟨rs, -, fs⟩ := g.reads _ _ hs
  obtain ⟨w,rf⟩ := h.wf.rf_total s l rs (by rwa [In,fs])
  obtain ⟨ww,-,wl,-⟩ := h.wf.rf_wf _ _ _ rf
  have nr := g.no_regress h hp hr hs src po rf
  obtain ⟨wp,np,-⟩ := g.pushes _ _ hp
  have ni : ¬X.IsInit w := fun init => nr (h.wf.co_init _ _ init wp
    ⟨l,wl,g.hit (.inl hp) hl⟩ (fun e => np (e ▸ init)))
  obtain ⟨j,hw⟩ := g.writes _ _ hl ww wl ni
  have eq : w = p := by
    rcases lt_trichotomy j i with ji | rfl | ij
    · exact (nr (g.order h t hw (.inl hp) ji)).elim
    · exact g.once hw (.inl hp)
    · rcases hw with hq | hc
      · exact (g.no_future h t hs hq ij rf).elim
      · exact (h.not_cause_rf rf (.inl (g.read_clear _ _ _ _ hs hc ij))).elim
  subst w
  obtain ⟨all,v⟩ := g.whole h hs (.inl hp) rf
  exact ⟨_,hp,src,all,value,v⟩

/-- When no later call has written the word yet, this call's write
supplies every last byte. This also applies to the final clear. -/
theorem last (hp : W.Store i p) (latest : ∀ j w, W.Store j w → j ≤ i) :
    ∀ l ∈ W.fp, ∀ w, X.Writes w → X.In w l → w = p ∨ X.co w p := by
  intro l hl w ww wl
  by_cases ini : X.IsInit w
  · obtain ⟨wp,np,-⟩ := g.store hp
    exact .inr (h.wf.co_init _ _ ini wp ⟨l,wl,g.hit hp hl⟩ (fun e => np (e ▸ ini)))
  obtain ⟨j,hw⟩ := g.writes _ _ hl ww wl ini
  rcases (latest j w hw).eq_or_lt with rfl | lt
  · exact .inl (g.once hw hp)
  · exact .inr (g.order h t hw hp lt)

end Good
end Lachesis.AllReduce.Word
