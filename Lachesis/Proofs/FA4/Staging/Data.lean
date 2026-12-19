import Proofs.FA4.Staging.Unique

/-!
# All staging accesses, including clipped and empty tensor boxes

A load of the input and a shared read feeding an output copy each have
their own unit event. The copies write exactly the value of that read.
-/

namespace Lachesis.FA4.Staging

open Lachesis.Front
open Lachesis.FA4.Matrix (Execution)

variable {ℓ : KLaunch} {d : KDecoded} {runs : Thread ℓ → List (StepOut Loc)} {f : Profile ℓ runs}
  {E : Type} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E} {e x : E} {l : Loc}

theorem Touch.data (h : Touch d f G e) : G.Data e := by
  cases h with
  | fill h => exact h.payload.data
  | consume h => exact h.payload.data
  | write h =>
    obtain ⟨_,_,he⟩ := h.ev
    exact .write he
  | drain h => exact h.payload.data

private theorem Payload.origin {op : AsyncOp} {t : Thread ℓ} {p : Point} {j : E}
    (H : Execution d f G) (h : Payload f G t p op j e) : G.originCta e = t.1.val := by
  obtain ⟨_,_,_,_,hi⟩ := h.point
  obtain ⟨_,he⟩ := Exec.unitOf_some h.issue.1
  have ho : G.originCta e = G.ctaOf j := by simp [Exec.originCta,he]
  exact ho.trans (H.events.own_cta hi)

theorem Touch.origin (H : Execution d f G) (h : Touch d f G e) (hl : G.In e l) :
    G.originCta e = G.home l := by
  obtain ⟨_,_,_,_,_,_,_,_,hhome,_⟩ := H.events
  rw [hhome]
  cases h with
  | fill h =>
    obtain ⟨_,_,_,rfl⟩ := h.range _ hl
    exact h.payload.origin H
  | consume h =>
    obtain ⟨_,_,_,rfl⟩ := h.inside _ hl
    exact h.payload.origin H
  | write h =>
    obtain ⟨_,_,_,rfl⟩ := h.range _ hl
    obtain ⟨_,_,he⟩ := h.ev
    have ho : G.originCta e = G.ctaOf e := by simp [Exec.originCta,he]
    exact ho.trans (H.events.own_cta he)
  | drain h =>
    obtain ⟨_,_,_,rfl⟩ := h.inside _ hl
    exact h.payload.origin H

theorem Input.read (h : Input d G e) : G.Reads e := by
  obtain ⟨_,_,_,he⟩ := h.ev
  simp [Exec.Reads,Exec.acc?,he,Lachesis.Op.reads]

theorem Input.no_write (h : Input d G e) : ¬G.Writes e := by
  obtain ⟨_,_,_,he⟩ := h.ev
  simp [Exec.Writes,Exec.acc?,he,Lachesis.Op.writes]

theorem Input.data (h : Input d G e) : G.Data e := by
  obtain ⟨_,_,_,he⟩ := h.ev
  exact .unit_read he

theorem Input.heap (h : Input d G e) (hl : G.In e l) : ∃ k b, l = .heap k b := by
  obtain ⟨_,_,_,_,_,_,he⟩ := h.reach _ hl
  exact allocLoc_heap he

theorem Shipped.data (h : Shipped d f G e) : G.Data e := by
  obtain ⟨_,_,_,_,_,_,_,_,he,_⟩ := h
  exact .copy he

theorem Shipped.heap (h : Shipped d f G e) (hl : G.In e l) : ∃ k b, l = .heap k b := by
  obtain ⟨_,_,_,_,_,he⟩ := h.output hl
  exact allocLoc_heap he

theorem Shipped.writes_num (h : Shipped d f G e)
    (hv : ∀ r, Touch d f G r → G.Reads r → ∃ n, G.rv r = .num n) :
    ∃ n, G.wv e = .num n := by
  obtain ⟨_,_,_,_,_,rd,_,drain,he,_⟩ := h
  have hr : G.Reads rd := by
    obtain ⟨_,_,he⟩ := drain.ev
    simp [Exec.Reads,Exec.acc?,he,Lachesis.Op.reads]
  simpa [Exec.wv,Exec.acc?,he] using hv rd (.drain drain) hr

theorem Input.disjoint (hc : Contract ℓ d) (h : Input d G e) (h' : Shipped d f G x)
    (hl : G.In e l) (hl' : G.In x l) : False := by
  obtain ⟨idx,hi,m,hm,n,hn,h₀⟩ := h.reach _ hl
  obtain ⟨_,_,_,_,hw,h₁⟩ := h'.output hl'
  obtain rfl := allocLoc_inj h₀ h₁
  exact hc.output_avoids hw hi hm hn

theorem Input.initial (H : Execution d f G) (hc : Contract ℓ d) (h : Input d G e)
    (hl : G.In e l) (hi : G.IsInit x) (hx : G.In x l) : ∃ n, G.wv x = .num n := by
  obtain ⟨idx,hidx,m,hm,n,hn,h₀⟩ := h.reach _ hl
  have hnum := hc.inputs idx hidx m hm n hn
  obtain ⟨k,b,rfl⟩ := allocLoc_heap h₀
  obtain ⟨l,v,he⟩ := hi
  simp only [Exec.In,Exec.fp,he,List.mem_singleton] at hx
  subst l
  have hv : v = ℓ.init d (.heap k b) := H.events.initial_value he
  have hw : G.wv x = v := by simp [Exec.wv,he]
  rw [hw,hv]
  simp only [Holds,h₀,Option.any_some,KLaunch.init,Loc.init] at hnum
  simp only [KLaunch.init,Loc.init]
  split
  · exact ⟨_,rfl⟩
  next hh => rw [hh] at hnum; contradiction

theorem Input.reads_num (H : Execution d f G) (hc : Contract ℓ d) (h : Input d G e)
    (hi : ∀ w l, G.Writes w → G.In w l → G.In e l → G.IsInit w) : ∃ n, G.rv e = .num n := by
  have he : ¬G.IsInit e := by
    obtain ⟨_,_,_,h⟩ := h.ev
    simp [Exec.IsInit,h]
  apply (H.admitted.wf.rv_wf e h.read).number
  intro w l hw
  obtain ⟨hw',_,hwl,hel⟩ := H.admitted.wf.rf_wf w l e hw
  obtain ⟨_,hnum⟩ := h.initial H hc hel (hi w l hw' hwl hel) hwl
  rw [hnum]
  rfl

end Lachesis.FA4.Staging
