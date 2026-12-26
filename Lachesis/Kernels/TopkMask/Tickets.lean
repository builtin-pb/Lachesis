import Kernels.TopkMask.Stamp
import Kernels.TopkMask.LaneMarks

/-! # All and only the increments of one group in an admitted history

The phase is assigned by the script, independently of the value read
by any increment. The coherence argument can then relate the two. -/

namespace Lachesis.TopkMask.History
open Front Exec Classical
set_option Elab.async false
variable {S : Launches} {H : History S} {T : ∀ t, H.Trace t} {F : ∀ t, (T t).Finish}
    {κ : Fin S.launches.length} {g m : Nat} {e : H.E} {t : S.Thread}

structure Tickets (T : ∀ t, H.Trace t) (F : ∀ t, (T t).Finish)
    (κ : Fin S.launches.length) (g : Nat) where
  valid : g < groups S.launches[κ].ℓ
  rows : Nat
  count : ∀ t : S.Thread, t.1 = κ → t.2.1.val/3 = g → (T t).seq.count = rows
  marks : Finset H.E
  phase : H.E → Nat
  cta : H.E → Nat
  mem : ∀ e ∈ marks, ∃ t : S.Thread, t.1 = κ ∧ t.2.1.val/3 = g ∧
    Trace.Stamp (F t) (phase e) e ∧ cta e = t.2.1.val%3
  contains : ∀ t : S.Thread, t.1 = κ → t.2.1.val/3 = g → ∀ m e, Trace.Stamp (F t) m e → e ∈ marks

namespace Tickets

theorem exists_of (T : ∀ t, H.Trace t) (F : ∀ t, (T t).Finish)
    (valid : g < groups S.launches[κ].ℓ) : Nonempty (Tickets T F κ g) := by
  obtain ⟨t,ht,hg,_,_⟩ := H.group_thread κ valid (c := 0) (u := 0) (by decide) (by decide)
  let tag := fun e (z : Nat × Nat) => ∃ t : S.Thread, t.1 = κ ∧ t.2.1.val/3 = g ∧
    Trace.Stamp (F t) z.1 e ∧ z.2 = t.2.1.val%3
  let M := {e | ∃ z, tag e z}
  have fin : M.Finite := by
    apply H.graph.finite_own
    rintro e ⟨_,t,_,_,mark,_⟩
    obtain ⟨_,_,q,i,_,he⟩ := mark.mark
    exact ⟨_,q,i,_,he⟩
  let pair := fun e => if h : e ∈ M then Classical.choose h else (0,0)
  refine ⟨⟨valid,(T t).seq.count,?_,fin.toFinset,fun e => (pair e).1,
    fun e => (pair e).2,?_,?_⟩⟩
  · intro v hv hc
    exact (T v).same_rows _ (hv.trans ht.symm) (hc.trans hg.symm)
  · intro e he
    have h := fin.mem_toFinset.mp he
    exact (show tag e (pair e) from by unfold pair; rw [dite_eq_left h]; exact Classical.choose_spec h)
  · intro v hv hc m e h
    exact fin.mem_toFinset.mpr ⟨(m,v.2.1.val%3),v,hv,hc,h,rfl⟩

variable (C : Tickets T F κ g)

def last : Nat := Sites.phase S.launches[κ].ℓ g C.rows

theorem last_eq (hk : t.1 = κ) (hg : t.2.1.val/3 = g) : (T t).finishPhase = C.last := by
  rw [Trace.finishPhase,C.count t hk hg,hg]
  exact congrArg (fun k : Fin S.launches.length => Sites.phase S.launches[k].ℓ g C.rows) hk

theorem small : 3*(C.last+1) ≤ 318 := by
  obtain ⟨t,ht,hg,_,_⟩ := H.group_thread κ C.valid (c := 0) (u := 0) (by decide) (by decide)
  rw [←C.last_eq ht hg]
  exact (T t).small

theorem tag (ht : t.1 = κ) (hg : t.2.1.val/3 = g) (s : Trace.Stamp (F t) m e) :
    e ∈ C.marks ∧ C.phase e = m ∧ C.cta e = t.2.1.val%3 := by
  have mem := C.contains t ht hg m e s
  obtain ⟨u,_,_,a,hc⟩ := C.mem e mem
  obtain rfl := Option.some.inj (a.issuer.symm.trans s.issuer)
  exact ⟨mem,a.same s,hc⟩

theorem once {f : H.E} (a : e ∈ C.marks) (b : f ∈ C.marks)
    (pm : C.phase e = C.phase f) (bc : C.cta e = C.cta f) : e = f := by
  obtain ⟨t,ht,hg,s,hc⟩ := C.mem e a
  obtain ⟨v,hv,hl,r,hb⟩ := C.mem f b
  obtain rfl := thread_inj t (ht.trans hv.symm) (by omega) (s.leader.trans r.leader.symm)
  exact s.once r pm

theorem final : H.FinalMarks κ g T F C.marks C.phase C.cta (C.last+1) := by
  intro t e ht hg lead he
  have seen := ((T t).exact_at (y := (F t).markEvent) he
    ((T t).reset_get ((F t).mark_get lead)) rfl).1
  have phase := Trace.reset_phase ((T t).before_reset he seen)
  obtain ⟨a,b,c⟩ := C.tag ht hg (.exit lead he)
  exact ⟨congrArg (·+1) (phase.trans (C.last_eq ht hg)),a,
    congrArg (·+1) (b.trans (C.last_eq ht hg)),c⟩

theorem reverse (a : e ∈ C.marks) (b : C.phase e = C.last) :
    ∃ t : S.Thread, t.1 = κ ∧ t.2.1.val/3 = g ∧ t.2.2.val = 0 ∧
      C.cta e = t.2.1.val%3 ∧
      H.X.ev e = .own t (t,(T t).path.pos ((T t).seq.endPos+2)) 0 (F t).markEvent := by
  obtain ⟨t,ht,hg,s,hc⟩ := C.mem e a
  rw [b,←C.last_eq ht hg] at s
  exact ⟨t,ht,hg,s.leader,hc,s.final⟩

end Tickets
end Lachesis.TopkMask.History
#print axioms Lachesis.TopkMask.History.Tickets.exists_of
#print axioms Lachesis.TopkMask.History.Tickets.final
