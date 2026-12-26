import Kernels.TopkMask.RangePrior
import Kernels.TopkMask.RangeResult

/-! # Races on parameters and global buffers

All parameter and input words are read-only. An output byte is
never read, and only one event can write it. A possible race on
the state buffer involves one aligned word in a single launch. -/

namespace Lachesis.TopkMask.History
open Front Exec

variable {S : Launches} {H : History S} {E F : H.E}
    {l : Option Nat × Loc}

theorem param_safe (H : History S) (hp : H.X.space l = .param) : ¬H.X.RaceAt l := by
  rintro ⟨_,_,hw,_,hi,_,hl,_⟩
  exact hi (H.param_only hp hw hl)

private theorem Input.location (h : H.Input E) (hl : H.X.In E l) :
    ∃ j a b, (a = 1 ∨ a = 2) ∧ l = (none,.heap (memory j a) b) := by
  obtain ⟨t,q,s,a,o,v,ha,_,_,he⟩ := h
  obtain ⟨_,hc⟩ := H.call t.1
  rw [In,fp_own he] at hl
  simp only [Ev.fp,List.map_map] at hl
  obtain ⟨b,_,rfl⟩ := List.mem_map.mp hl
  exact ⟨t.1.val,a,o+b,ha,hc.byte a (o+b)⟩

private theorem private_write (hw : H.X.Writes E) (hi : ¬H.X.IsInit E) (hl : H.X.In E l)
    (hg : H.X.space l = .global) (nonstate : ∀ b, l ≠ (none,.heap 0 b)) :
    ∃ t o, o % 4 = 0 ∧ H.Word E t 3 o := by
  obtain ⟨t,⟨_,_,_,h⟩|⟨_,_,_,_,h⟩⟩ := H.layout E l hw hi hl hg
  · obtain ⟨_,_,eq⟩ := (h.mem _).mp hl
    exact (nonstate _ eq.symm).elim
  · exact ⟨t,_,by simp [offset],h⟩

theorem private_safe (H : History S) (hg : H.X.space l = .global)
    (nonstate : ∀ b, l ≠ (none,.heap 0 b)) : ¬H.X.RaceAt l := by
  rintro ⟨e,f,we,mem,ie,if',le,lf,unit,notAtomic,_⟩
  have ne := ne_of_conflict we ie unit notAtomic
  rcases mem with read|wf
  · rcases H.only_input read lf hg with ⟨_,_,_,_,_,_,hf⟩|input
    · rw [In,hf] at lf
      obtain ⟨_,_,eq⟩ := List.mem_map.mp lf
      exact nonstate _ eq.symm
    · obtain ⟨_,_,_,ha,rfl⟩ := input.location lf
      exact ie (H.layout.input_init ha we le)
  · obtain ⟨t,o,ho,hw⟩ := private_write we ie le hg nonstate
    obtain ⟨u,p,hp,hw'⟩ := private_write wf if' lf hg nonstate
    obtain ⟨b,hb,h⟩ := (hw.mem _).mp le
    obtain ⟨c,hc,h'⟩ := (hw'.mem _).mp lf
    obtain ⟨eq,hit⟩ := Loc.heap.inj (Prod.mk.inj (h.trans h'.symm)).2
    have ht : t.1 = u.1 := Fin.ext (((memory_eq (by decide) (by decide)).mp eq).2.resolve_left (by decide))
    obtain rfl : p = o := by omega
    exact ne (hw.unique hw' ht).2

theorem state_access (H : History S) {b : Nat} {a : H.E} (hm : H.X.IsMemOp a)
    (hi : ¬H.X.IsInit a) (hl : H.X.In a (none,.heap 0 b)) : ∃ t, H.StateAccess a t := by
  obtain ⟨t,h⟩ := H.global_access hm hi hl (H.heap_global _ _)
  cases h with
  | state h => exact ⟨t,h⟩
  | input h =>
    obtain ⟨_,_,_,ha,eq⟩ := h.location hl
    have := (Loc.heap.inj (Prod.mk.inj eq).2).1
    unfold memory at this
    split at this <;> omega
  | output _ _ _ _ h _ =>
    obtain ⟨_,_,eq⟩ := (h.mem _).mp hl
    have := (Loc.heap.inj (Prod.mk.inj eq).2).1
    simp [memory] at this

theorem Word.group {t : S.Thread} {o : Nat} (h : H.Word E t 0 o) :
    o / 3104 = t.2.1.val / 3 := by
  have first : H.X.In E (none,.heap 0 o) := (h.mem _).mpr ⟨0,by decide,rfl⟩
  have ni : ¬H.X.IsInit E := by
    rintro ⟨_,_,he⟩
    have := h.thread
    simp [thOf,he] at this
  obtain ⟨u,a⟩ := H.state_access (.inr h.writes) ni first
  have group := a.group first
  obtain ⟨_,_,_,_,hu,_⟩ := a
  obtain rfl := Option.some.inj (hu.symm.trans h.thread)
  exact group

theorem state_race (H : History S) {b : Nat} (race : H.X.RaceAt (none,.heap 0 b)) :
    ∃ (t u : S.Thread), ∃ e f o, t.1 = u.1 ∧ t.2.1.val / 3 = u.2.1.val / 3 ∧
      e ≠ f ∧ o % 4 = 0 ∧ o + 4 ≤ 2^20 ∧
      H.Word e t 0 o ∧ H.StateAccess f u ∧ H.X.fp f = H.X.fp e ∧ H.X.IsMemOp f ∧
      ¬H.X.AtomicWith e f ∧ ¬H.X.Cause e f ∧ ¬H.X.Cause f e := by
  obtain ⟨e,f,we,mf,ie,if',le,lf,unit,na,ef,fe,_⟩ := race
  have hg := H.heap_global 0 b
  have hs : H.X.space (none,.heap 0 b) ≠ .res := by rw [hg]; decide
  obtain ⟨t,hw⟩ := H.state_access (.inr we) ie le
  obtain ⟨u,hu⟩ := H.state_access mf if' lf
  obtain ⟨o,ho,bound,word⟩ := hw.write we
  have group := (hw.group le).symm.trans (hu.group lf)
  refine ⟨t,u,e,f,o,?_,group,ne_of_conflict we ie unit na,ho,bound,word,hu,?_,mf,na,ef,fe⟩
  · obtain ⟨_,_,_,_,thread,_⟩ := hu
    rcases lt_trichotomy t.1.val u.1.val with lt|eq|gt
    · exact (ef (H.between_data word.thread thread mf lf hs lt)).elim
    · exact Fin.ext eq
    · exact (fe (H.between_data thread word.thread (.inr we) le hs gt)).elim
  · obtain ⟨p,hp,_,_,_,fp⟩ := hu
    rw [In,fp] at lf
    obtain ⟨i,hi,eq⟩ := List.mem_map.mp lf
    have := List.mem_range.mp hi
    obtain ⟨j,hj,eq'⟩ := (word.mem _).mp le
    have := (Loc.heap.inj (Prod.mk.inj (eq.trans eq'.symm)).2).2
    obtain rfl : p = o := by omega
    exact fp.trans word.footprint.symm

end Lachesis.TopkMask.History
#print axioms Lachesis.TopkMask.History.param_safe
#print axioms Lachesis.TopkMask.History.private_safe
#print axioms Lachesis.TopkMask.History.state_race
