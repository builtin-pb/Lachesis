import Kernels.GatedDelta.ExistsWave

/-! # Resuming the cut

Use the existing wave for a single line, carrying the layout of the
replayed unit with its valid record. The existing proof of a joint stall
then applies unchanged to threads that are all waiting at meetings or polls.
-/

namespace Lachesis.GatedDelta.Serial
open Exist

section Posting
variable {Th Cta Clu L R : Type} {P : Prog Th Cta Clu L R}

private theorem data_step [Fintype Th] [DecidableEq Cta] [DecidableEq Clu] [DecidableEq R] {r : StepOut L}
    (fit : Basis P) (own : ∀ x ∈ r.own.flatten, ∀ l ∈ x.fp, P.space l ≠ .res)
    (unit : ∀ b ∈ r.unit.flatten, b.op.writes → ∀ l ∈ b.fp, ¬Control P l)
    (x : Effect L) (h : x ∈ steps r) (hw : x.wv ≠ none) (l : L) (hl : l ∈ x.fp) :
    ¬Control P l := by
  rcases List.mem_append.mp h with h | h
  · obtain ⟨bs,hbs,h⟩ := List.mem_flatMap.mp h
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp h
    exact unit _ (List.mem_flatten.mpr ⟨_,hbs,mem_byTier.mp hb⟩)
      (by simpa [effect] using hw) l hl
  · obtain ⟨y,hy,he⟩ := List.mem_filterMap.mp h
    cases y <;> simp only [ownStep,reduceCtorEq,Option.some.injEq] at he
    subst x
    exact fun h => own _ hy _ hl (fit.control h).1

variable [DecidableEq Th] [DecidableEq Cta] [DecidableEq Clu]
  [DecidableEq L] [DecidableEq R] [Inhabited Cta] [Inhabited Clu] [Inhabited L] [Fintype Th] {a : Cut P}

theorem one (geo : Basis P) {t : Th} {r : StepOut L} {z : TState R}
    (valid : Valid (P.env t) (a.s t) r z)
    (fits : UnitFits P r) (serial : Exist.Serial P.space a.memory r) (meets : z.meets = (a.s t).meets)
    (clu : z.clu = (a.s t).clu) (noMeet : ∀ l o y, Ev.meet l o y ∉ r.own.flatten)
    (data : ∀ x ∈ r.own.flatten, ∀ l ∈ x.fp, P.space l ≠ .res)
    (failed : ∀ n, Ev.issue (.tryCancel n) ∈ r.own.flatten → P.answer n = some none)
    (called : Ev.launchDependents false ∉ r.own.flatten) :
    ∃ w : Wave a, w.group = {t} ∧ w.dest t = z ∧ Whole w.extended := by
  have posted : Posted a (fun _ => none) t r z :=
    ⟨valid,by simp,fun l o y => by simp [noMeet],⟨failed,fits⟩,called⟩
  let w : Wave a := {
    group := {t}
    recOf := fun _ => r
    dest := fun _ => z
    offers := fun _ => none
    xs := Timeline.atThread t (stages r)
    on := fun u hu => by obtain rfl := Finset.mem_singleton.mp hu; exact posted
    off := fun _ _ => rfl
    frames := fun u hu => by
      obtain rfl := Finset.mem_singleton.mp hu
      rw [Timeline.column_at,ite_eq_left rfl]
    quiet := fun u hu => by
      rw [Timeline.column_at,ite_eq_right (Ne.symm (Finset.notMem_singleton.mp hu))] }
  have whole : w.Whole := by
    intro u hu
    obtain rfl := Finset.mem_singleton.mp hu
    exact (Timeline.column_at _ _ _).trans (ite_eq_left rfl)
  have eq : Timeline.events w.xs = steps r :=
    (Timeline.events_at t (stages r)).trans (stages_flatten ⟨valid.issueAlone,Realizable.sourced valid⟩)
  have scan : Scan P.space a.memory (Timeline.events w.xs) := eq.symm ▸ serial
  have unchanged (u : Th) : (w.state u).meets = (a.s u).meets ∧
      (w.state u).clu = (a.s u).clu := by
    by_cases hu : u = t
    · subst u
      rw [show w.state t = z from ite_eq_left (Finset.mem_singleton_self t)]
      exact ⟨meets,clu⟩
    · rw [show w.state u = a.s u from ite_eq_right (mt Finset.mem_singleton.mp hu)]; exact ⟨rfl,rfl⟩
  have cl : w.Clocks := by
    constructor
    · intro u v h
      rw [(unchanged u).2,(unchanged v).2]
      exact a.clocks _ _ h
    · exact fun u => (unchanged u).1.ge
    · intro u _ x hx c μ n hl
      exact (data x hx _ hl (geo.words.1 c μ n).1).elim
  have credit : w.extended.Intact → Exist.Cut.Credit P w.finalMem := by
    intro intact c b
    unfold Wave.finalMem
    have new : (w.rs t)[(a.rs t).length]? = some r := w.next (Finset.mem_singleton_self t)
    rw [eq,keeps (M := a.memory) (Q := Control P)
      (data_step geo data (intact _ _ _ new)) _ (.inr (.inl ⟨c,b,rfl⟩))]
    exact a.credit c b
  exact ⟨w,rfl,rfl,w.advance geo scan whole cl credit⟩

end Posting

variable {Th Cta Clu L R : Type} [DecidableEq Th] [DecidableEq Cta] [DecidableEq Clu]
  [DecidableEq L] [DecidableEq R] [Inhabited Cta] [Inhabited Clu] [Inhabited L] [Fintype Th]
  {P : Prog Th Cta Clu L R}

reuse_serial Grows

theorem polled (geo : Basis P) {a : Cut P} {t : Th} {r : StepOut L} {z : TState R}
    (h : Polled P (P.env t) (a.s t) r z) (serial : Exist.Serial P.space a.memory r) : Grows a := by
  have single : ∃ w : Wave a, w.group = {t} ∧ w.dest t = z ∧ Whole w.extended := by
    refine one (t := t) geo h.valid (by simp [UnitFits, h.units]) serial h.meets h.clu ?_ ?_ ?_ ?_
    · intro l o y hx
      obtain ⟨_,e,_⟩ := h.own _ hx
      contradiction
    · intro x hx l hl
      obtain ⟨b,rfl,hb⟩ := h.own _ hx
      exact (hb _ hl).1
    · intro n hx
      obtain ⟨_,e,_⟩ := h.own _ hx
      contradiction
    · intro hx
      obtain ⟨_,e,_⟩ := h.own _ hx
      contradiction
  obtain ⟨w,hg,_,whole⟩ := single
  exact ⟨w,⟨t,by rw [hg]; simp⟩,whole⟩

set_option maxHeartbeats 4000000 in
reuse_serial waiting

reuse_serial Invariant.maximal, stopCut_nil, stopCut_bound, stopCut_end, protection_of_safe
reuse_serial nothing_answers, PlacedMaps.placed, Prefix.serial, Prefix.executes, Prefix.runs

end Lachesis.GatedDelta.Serial
