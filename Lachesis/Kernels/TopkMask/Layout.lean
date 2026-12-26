import Kernels.TopkMask.Thread
import Kernels.TopkMask.RangeHandshake
import Kernels.TopkMask.LaneBarRun
import Kernels.TopkMask.RadixTagged
import Kernels.TopkMask.RadixPositions

/-! # Where a thread can write

This part of the argument is prior to any agreement on k or the
barrier sites. In particular it is safe to use the result to determine
the branches taken by all the threads, on a partial graph as well. -/

namespace Lachesis.TopkMask.History
open Front Exec

variable {S : Launches} {H : History S} {t : S.Thread}
  {i r j k l n m pc phase d : Nat} {E : H.E} {x : Ev (Option Nat × Loc)}
  {z : Record} {b : Option Nat × Loc} {xs : Actions}

namespace Allowed

variable (mem : H.X.IsMemOp E) (hl : H.X.In E b) (hg : H.X.space b = .global)
    (he : H.X.ev E = .own t (t,n) k x)
include mem hl hg he

theorem of_pass (pass : Radix.Pass t i phase d m xs) (hit : (pc,z) ∈ xs)
    (own : (z.own[k]?).bind (·[j]?) = some x) : H.StateAccess E t := by
  obtain ⟨a,rfl⟩ := pass
  obtain ⟨u,hu⟩ := List.mem_iff_getElem?.mp hit
  obtain ⟨s,hs,_,_,⟨_,hs'⟩ | ⟨_,hb⟩⟩ := a.position hu
  · rcases (a.access (List.mem_of_getElem? hs') own hs).layout with
        ⟨o,op,hal,ho,rfl⟩|⟨o,op,rfl⟩|⟨f,rfl⟩
    · exact state he ho hal
    · exact of_shared hl hg he
    · simp [IsMemOp,Reads,Writes,acc?,he] at mem
  · exact of_meeting hl hg he (Lane.Meeting.of_item (Radix.bar_line hs) hb) own

theorem of_turn {a : Turn} (hr : r < rows S.launches[t.1].ℓ) (good : a.Correct t i r)
    (hit : (pc,z) ∈ a.actions) (own : (z.own[k]?).bind (·[j]?) = some x) :
    H.Global E t := by
  unfold Turn.Correct at good
  split at good
  · obtain ⟨o,first,passes,last,hf,hp,hm,eq⟩ := good
    rw [eq] at hit
    simp only [List.mem_append] at hit
    rcases hit with ((hit|hit)|hit)|hit
    · obtain ⟨_,hi⟩ := List.mem_iff_getElem?.mp hit
      exact .input (of_stage hl hg he hr hi own)
    · obtain ⟨_,hi⟩ := List.mem_iff_getElem?.mp hit
      exact .state (of_start mem hl hg he hf hi own)
    · obtain ⟨d,hd,hit⟩ := List.mem_flatMap.mp hit
      exact .state (of_pass mem hl hg he (hp d (List.mem_range.mp hd)) hit own)
    · obtain ⟨_,hi⟩ := List.mem_iff_getElem?.mp hit
      exact of_mask hl hg he hr hm hi own
  · obtain ⟨o,last,hh,eq⟩ := good
    rw [eq] at hit
    rcases List.mem_append.mp hit with hit|hit
    · obtain ⟨_,hi⟩ := List.mem_iff_getElem?.mp hit
      exact of_vector he hr (Copy.outputs t r a.meets o) hi own
    · obtain ⟨_,hi⟩ := List.mem_iff_getElem?.mp hit
      exact .state (of_handoff mem hl hg he hh hi own)

omit mem in
private theorem param {p : Var} {v : Val} (hp : text.program.params[i]? = some p)
    (own : ((paramRecord t p v).own[k]?).bind (·[j]?) = some x) : False := by
  have hx := Lane.mem_flat own
  simp [paramRecord] at hx
  subst x
  rw [In,fp_own he] at hl
  simp only [Ev.fp,List.map_map] at hl
  obtain ⟨c,_,rfl⟩ := List.mem_map.mp hl
  have h : Space.param = .global := (H.param_space hp t.1 c).symm.trans hg
  cases h

theorem not_entry (entry : (pc,z) ∈ Entry.first t)
    (own : (z.own[k]?).bind (·[j]?) = some x) : False := by
  rcases Entry.first_mem t entry with ⟨_,_,rfl⟩|⟨_,_,hp,rfl⟩
  · have hx := Lane.mem_flat own
    simp at hx
    subst x
    simp [IsMemOp,Reads,Writes,acc?,he] at mem
  · exact param hl hg he hp own

omit mem in
theorem not_argument (arg : (pc,z) ∈ Entry.argument t 72 3)
    (own : (z.own[k]?).bind (·[j]?) = some x) : False := by
  obtain ⟨_,hp,_,rfl⟩ := Entry.argument_mem t arg
  exact param hl hg he hp own

private theorem of_full (s : Sequence t 0) (hit : (pc,z) ∈ s.full)
    (own : (z.own[k]?).bind (·[j]?) = some x) : H.Global E t := by
  rcases List.mem_append.mp hit with entry|hit
  · exact (not_entry mem hl hg he entry own).elim
  rcases List.mem_append.mp hit with work|last
  · obtain ⟨i,hi,hpart⟩ := List.mem_flatMap.mp work
    have hi := List.mem_range.mp hi
    rcases List.mem_append.mp hpart with load|more
    · exact (not_argument hl hg he load own).elim
    rcases List.mem_cons.mp more with eq|body
    · obtain ⟨_,rfl⟩ := Prod.mk.inj eq
      have hx := Lane.mem_flat own
      simp [kRecord] at hx
      subst x
      have hr := (s.valid i).mp hi
      rw [Nat.zero_add] at hr
      refine .input ⟨t,_,k,1,4 * assigned t i,_,.inl rfl,by simp,?_,he⟩
      simp only [↓reduceIte]
      omega
    exact of_turn mem hl hg he ((s.valid i).mp hi) (s.rows_ok i hi) body own
  · obtain ⟨_,hit⟩ := List.mem_iff_getElem?.mp last
    exact .state (of_finish mem hl hg he s.finish hit own)

end Allowed

theorem global_access (H : History S) {E : H.E} (hm : H.X.IsMemOp E)
    (hi : ¬H.X.IsInit E) (hl : H.X.In E b) (hg : H.X.space b = .global) :
    ∃ t, H.Global E t := by
  obtain ⟨_,_,_,hn,_⟩ := H.graph
  rcases Prog.name_cases hn H.noUnits E with ⟨_,_,h⟩|⟨t,_,_,_,_,_,_,he⟩
  · exact (hi ⟨_,_,h⟩).elim
  obtain ⟨T⟩ := H.trace t
  obtain ⟨_,_,_,_,_,hr,_,ho⟩ := T.cover he
  exact ⟨t,Allowed.of_full hm hl hg he T.seq (List.mem_of_getElem? hr) ho⟩

theorem only_input (H : History S) {E : H.E}
    (hr : H.X.Reads E) (hl : H.X.In E b) (hg : H.X.space b = .global) :
    (∃ t, H.StateAccess E t) ∨ H.Input E := by
  obtain ⟨t,h⟩ := H.global_access (.inl hr) hr.not_init hl hg
  cases h with
  | state h => exact .inl ⟨t,h⟩
  | input h => exact .inr h
  | output _ _ _ _ _ no => exact (no hr).elim

theorem layout (H : History S) : H.Layout := by
  intro E b hw hi hl hg
  obtain ⟨t,h⟩ := H.global_access (.inr hw) hi hl hg
  refine ⟨t,?_⟩
  cases h with
  | state h => exact .inl (h.write hw)
  | input h => exact (h.no_write hw).elim
  | output r c hr hc hw _ => exact .inr ⟨r,hr,c,hc,hw⟩

end Lachesis.TopkMask.History
#print axioms Lachesis.TopkMask.History.layout
#print axioms Lachesis.TopkMask.History.only_input
