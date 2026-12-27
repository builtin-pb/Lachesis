import Kernels.GatedDelta.ExistsPrefix

/-! # Attaching layout to a posted record

A rendezvous never executes the independent tensor-copy line. Its
work and that of a poll are covered by the original placement proof.
For an independent instruction the replay supplies the layout.
-/

namespace Lachesis.GatedDelta.Serial
open Exist

variable {Th Cta Clu L R : Type} [DecidableEq Th] [DecidableEq Cta] [DecidableEq Clu]
  [DecidableEq L] [DecidableEq R] [Inhabited Cta] [Inhabited Clu] [Inhabited L] [Fintype Th]
  {P : Prog Th Cta Clu L R} {a : Cut P}

structure Posted (a : Cut P) (offers : Th → Option Offer) (t : Th)
    (r : StepOut L) (z : TState R) : Prop where
  valid : Valid (P.env t) (a.s t) r z
  named : ∀ o, offers t = some o → a.Named t
  meets : ∀ l o y, Ev.meet l o y ∈ r.own.flatten ↔
    a.slot t = l ∧ offers t = some o ∧ y = a.gather offers l
  /-- The two obligations on a new record that do not involve the offers.
  They travel together when `Frontier.finish` changes the offers. -/
  failed : (∀ n, Ev.issue (.tryCancel n) ∈ r.own.flatten → P.answer n = some none) ∧ UnitFits P r
  called : Ev.launchDependents false ∉ r.own.flatten

structure Wave (a : Cut P) where
  group : Finset Th
  offers : Th → Option Offer
  recOf : Th → StepOut L
  dest : Th → TState R
  xs : Timeline Th L
  on : ∀ t ∈ group, Posted a offers t (recOf t) (dest t)
  off : ∀ t ∉ group, offers t = none
  frames : ∀ t ∈ group, Timeline.column xs t <+: stages (recOf t)
  quiet : ∀ t ∉ group, Timeline.column xs t = []

reuse_serial Wave.run, Wave.met, Wave.mono, Wave.last

namespace Wave
variable (w : Wave a)

noncomputable def extended : Prefix P :=
  ⟨a.fit,w.rs,w.state,w.run,w.met,fun t i j n h => by
    rcases w.own_cases h with ⟨_,hx⟩ | ⟨_,ht,hx⟩
    · exact a.failed _ _ _ _ hx
    · exact (w.on _ ht).failed.1 n hx,fun t r h => by
    obtain ⟨i,h⟩ := List.mem_iff_getElem?.mp h
    by_cases hi : i < (a.rs t).length
    · exact a.called t r (List.mem_of_getElem? ((w.prior hi).symm.trans h))
    · obtain ⟨_,ht,rfl⟩ := w.last h hi
      exact (w.on t ht).called,
    w.key,w.mono,fun t r h => by
    obtain ⟨i,h⟩ := List.mem_iff_getElem?.mp h
    by_cases hi : i < (a.rs t).length
    · exact a.placed t r (List.mem_of_getElem? ((w.prior hi).symm.trans h))
    · obtain ⟨_,ht,rfl⟩ := w.last h hi
      exact (w.on t ht).failed.2⟩

end Wave

reuse_serial Wave.advance, Wave.next, Wave.Clocks, Wave.Whole, Wave.finalMem, Wave.longer
reuse_serial Frontier.offers, Frontier.instanceAt, Frontier.present, Lane.Present.active, Lane.Present.mask, Lane.Present.named

namespace Frontier
variable (F : Frontier a) {t : Th}

-- Keep the section parameters of the lemma used by Frontier.finish.
set_option linter.unusedSectionVars false in
theorem posted (ht : t ∈ F.crew) {pre ys r z}
    (h : Lane.Made (P.env t) (a.s t) (F.arg t) (F.instanceAt t) pre ys r z) :
    Posted a F.offers t r z := by
  refine ⟨h.valid,fun _ _ => (F.present _ ht).named,fun l o y => ?_,⟨fun _ he => (h.failed _ he).elim,?_⟩,h.called⟩
  case refine_2 =>
    apply UnitFits.placed a.fit h.valid
    obtain ⟨g,line,_⟩ := (F.present t ht).active
    intro u hu x hx b hb
    obtain ⟨_,_,_,_,_,_,_,_,_,eq,_⟩ := (Realizable.unit_facts h.valid hu).2.2.2 x hx b hb
    have e := (Prod.mk.inj (Option.some.inj (line.symm.trans eq))).2
    exact (F.present t ht).mask (by rw [e]; rfl)
  rw [h.meets, show F.offers t = some ⟨(a.s t).pc,F.arg t⟩ from ite_eq_left ht, Option.some.injEq]
  change l = a.slot t ∧ _ ↔ _
  constructor
  · rintro ⟨rfl,rfl,rfl⟩
    exact ⟨rfl,rfl,rfl⟩
  · rintro ⟨rfl,rfl,rfl⟩
    exact ⟨rfl,rfl,rfl⟩

end Frontier

-- Keep the section parameters of the lemma used by the joint stall proof.
set_option linter.unusedSectionVars false in
theorem Polled.posted {r : StepOut L} {z : TState R} {a : Cut P} {offers : Th → Option Offer} {t : Th}
    (h : Polled P (P.env t) (a.s t) r z) (off : offers t = none) :
    Posted a offers t r z := by
  refine ⟨h.valid,by simp [off],?_,⟨?_,by simp [UnitFits,h.units]⟩,?_⟩
  · intro l o y
    simp only [off,reduceCtorEq,false_and,and_false,iff_false]
    intro hx
    obtain ⟨_,e,_⟩ := h.own _ hx
    contradiction
  · intro n hx
    obtain ⟨_,e,_⟩ := h.own _ hx
    contradiction
  · intro hx
    obtain ⟨_,e,_⟩ := h.own _ hx
    contradiction

end Lachesis.GatedDelta.Serial
