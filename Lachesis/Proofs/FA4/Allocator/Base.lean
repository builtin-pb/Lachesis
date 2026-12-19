import Proofs.FA4.Allocator.Word
import Proofs.Kit.Safety

/-! # Safety of the shared slot and local ownership of the allocator -/

namespace Lachesis.FA4.Allocator

open Lachesis.Front
open Protocol (At)
attribute [local irreducible] rectangle

variable {ℓ : KLaunch} {runs : Thread ℓ → List (StepOut Loc)} {E : Type}
  {d : KDecoded} {f : Profile ℓ runs} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {t u : Thread ℓ} {c k : Nat} {a b w : E} {p : Point} {l : Loc}
  {x : Access Loc Empty .thread} {v : Val}

theorem Here.origin (ha : Here f G t p k a x) (H : Context d f G) :
    G.originCta a = t.1.val := by
  obtain ⟨_,_,he⟩ := ha
  have ho : G.originCta a = G.ctaOf a := by simp [Exec.originCta,he]
  exact ho.trans (H.events.own_cta he)

namespace Context

variable (H : Context d f G)
include H

theorem home : G.home = Loc.home := by
  obtain ⟨_,_,_,_,_,_,_,_,hh,_⟩ := H.events
  exact hh

theorem base_local (hl : l ∈ FA4.slot c) (hi : ¬G.IsInit a) (ha : G.In a l) :
    G.originCta a = G.home l := by
  have hv := H.base hi ha hl
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hl
  rw [H.home]
  cases hv with
  | store ht h => exact (h.origin H).trans ht.1
  | load hc _ h => exact (h.origin H).trans hc

theorem base_writer (hl : l ∈ FA4.slot c) (hw : G.Writes w) (hi : ¬G.IsInit w) (ha : G.In w l) :
    ∃ t : Thread ℓ, Lead c t ∧ Here f G t ⟨0,0,556⟩ 4 w ⟨FA4.slot c,.write .weak 0⟩ := by
  cases H.base hi ha hl with
  | store ht h =>
    have hpt := h.position H.events.upTo
    obtain ⟨_,_,_,_,_,_,he⟩ := H.grant ht hpt.reached
    cases H.same_take ht (.inr (.inr rfl)) hpt (he.position H.events.upTo)
    exact ⟨_,ht,he⟩
  | load _ _ h =>
    obtain ⟨_,_,he⟩ := h
    simp [Exec.Writes,Exec.acc?,he,Op.writes] at hw

theorem base_order (hl : l ∈ FA4.slot c) (hne : a ≠ b)
    (hw : G.Writes a) (hi : ¬G.IsInit a) (hj : ¬G.IsInit b) (ha : G.In a l) (hb : G.In b l) :
    G.Cause a b := by
  obtain ⟨t,ht,he⟩ := H.base_writer hl hw hi ha
  cases H.base hj hb hl with
  | store ht' h =>
    cases ht.unique ht'
    exact (hne (H.same_take ht (.inr (.inr rfl)) (he.position H.events.upTo) (h.position H.events.upTo))).elim
  | load hc ht' h =>
    obtain ⟨u,w,hu,h',_,hc'⟩ := H.publish hc ht' h
    cases ht.unique hu
    cases H.same_take ht (.inr (.inr rfl)) (he.position H.events.upTo) (h'.position H.events.upTo)
    exact hc'

theorem base_fed (hl : l ∈ FA4.slot c) : G.FedAt l := by
  intro a w hr hi _ ha hw hw'
  by_cases hinit : G.IsInit w
  · cases H.base hi ha hl with
    | load hc ht h =>
      obtain ⟨_,x,_,hx,hne,hc⟩ := H.publish hc ht h
      have hxl : G.In x l := by rw [Exec.In,hx.fp]; exact hl
      exact .inr (.inr ⟨x,hx.wr rfl,hxl,H.admitted.wf.co_init _ _ hinit (hx.wr rfl)
        ⟨l,hw',hxl⟩ (by rintro rfl; exact hx.ni hinit),hne,hc⟩)
    | store _ h =>
      obtain ⟨_,_,he⟩ := h
      simp [Exec.Reads,Exec.acc?,he,Op.reads] at hr
  obtain ⟨_,_,_,_,he⟩ := H.base_writer hl hw hinit hw'
  exact .inl ⟨0,by simp [Exec.wv,Exec.acc?,he]⟩

theorem base_defined (hl : l ∈ FA4.slot c) (hi : ¬G.IsInit a) (ha : G.In a l) :
    ∀ y ∈ G.acc? a, y.2.defined := by
  cases H.base hi ha hl with
  | load hc ht h =>
    obtain rfl := H.value hc ht h
    obtain ⟨_,_,he⟩ := h
    simp [Exec.acc?,he,Op.defined,Val.obj]
  | store _ h =>
    obtain ⟨_,_,he⟩ := h
    simp [Exec.acc?,he,Op.defined]

theorem base_write (hl : l ∈ FA4.slot c) (hw : G.Writes w) (ha : G.In w l) :
    (G.wv w).obj = false ∧ (G.wv w).owed = false := by
  by_cases hi : G.IsInit w
  · rw [H.initial hi ha]
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hl
    exact ⟨rfl,rfl⟩
  obtain ⟨_,_,_,_,he⟩ := H.base_writer hl hw hi ha
  simp [Exec.wv,Exec.acc?,he,Val.obj,Val.owed]

end Context
end Lachesis.FA4.Allocator
