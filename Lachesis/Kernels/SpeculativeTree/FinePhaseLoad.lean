import Kernels.SpeculativeTree.Origin
import Kernels.SpeculativeTree.ChunkTrace

/-! # Different valid replies in one state preserve every load footprint -/

namespace Lachesis.SpeculativeTree.Fine
open Front Flow
variable {S : Launches} {n : Nat} {calls : Nat → Batch}
  {H : History S programs n calls} {t : S.Thread}
  {r r' : Record} {s z z' : State} {fp : List Location} {v : Val}

def WeakHead (r : Record) (fp : List Location) (v : Val) :=
  (r.own[0]?).bind (·[0]?) = some (.acc ⟨fp,.read .weak .ret v⟩)

private theorem WeakHead.no_meet {i : Instr Reg} {f ord u p rest post ok}
    (hit : WeakHead r fp v)
    (step : meetStep (S.prog.env t) s i f ord u p rest post ok = some (r,z)) : False := by
  obtain ⟨_,e,_⟩ := meetStep_read step
  subst r
  simp only [WeakHead] at hit
  split_ifs at hit <;> cases hit

private theorem WeakHead.ordinary {i : Instr Reg} {u : Told} {p : Pick}
    (hit : WeakHead r fp v) (hi : Dispatch.Bar.ordinary i)
    (step : Instr.step (S.prog.env t) s u p i = some (r,z)) :
    ∃ sp k ds a, i = .ld .weak sp k ds a := by
  cases i <;> cases hi
  case ld sem sp k ds a =>
    rw [Instr.step] at step
    obtain ⟨_,_,_,_,_,rfl,_⟩ := loadStep_cases step
    obtain ⟨st,hs,hx⟩ := Option.bind_eq_some_iff.mp hit
    cases hs
    obtain ⟨⟨_,_,_⟩,_,e⟩ := List.mem_map.mp (List.mem_of_getElem? hx)
    cases e
    exact ⟨_,_,_,_,rfl⟩
  case st =>
    simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq,Prod.mk.injEq] at step
    obtain ⟨_,_,_,_,_,_,rfl,_⟩ := step
    obtain ⟨st,hs,hx⟩ := Option.bind_eq_some_iff.mp hit
    cases hs
    obtain ⟨⟨_,_⟩,_,e⟩ := List.mem_map.mp (List.mem_of_getElem? hx)
    cases e
  case shfl =>
    simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff] at step
    obtain ⟨_,_,_,_,_,_,h⟩ := step
    exact (hit.no_meet h).elim
  case vote =>
    simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff] at step
    obtain ⟨_,_,h⟩ := step
    exact (hit.no_meet h).elim
  case barWarp =>
    simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff] at step
    obtain ⟨_,_,_,_,h⟩ := step
    exact (hit.no_meet h).elim
  all_goals
    simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq,Prod.mk.injEq] at step
    cases_type* Exists And
    subst_vars
    cases hit

theorem WeakHead.same (hit : WeakHead r fp v) (H : History S programs n calls)
    (hr : Valid (S.prog.env t) s r z) (hr' : Valid (S.prog.env t) s r' z') :
    ∃ ls u w, r = readVec ls .weak u ∧ r' = readVec ls .weak w := by
  cases line : (S.prog.env t).code[s.pc]? with
  | none => simp [Valid,line] at hr
  | some pair =>
    obtain ⟨g,i⟩ := pair
    rw [Valid,line] at hr hr'
    rcases post_of_step hr with ⟨on,u,p,step⟩|⟨_,rfl,_⟩
    case inr => cases hit
    rcases post_of_step hr' with ⟨_,w,q,step'⟩|⟨off,_⟩
    case inr => cases on.symm.trans off
    rcases Meet.line H line with bar|reg|extra
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj bar
      simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff,
        Option.pure_def,Option.bind_some] at step
      obtain ⟨_,_,_,_,_,_,h⟩ := step
      exact (hit.no_meet h).elim
    · obtain ⟨sp,k,ds,a,rfl⟩ := hit.ordinary reg step
      simp only [Instr.step,loadStep,Option.bind_eq_bind,Option.bind_eq_some_iff,
        Option.pure_def,Option.some.injEq,Prod.mk.injEq] at step step'
      obtain ⟨b,hb,ls,hl,rfl,_⟩ := step
      obtain ⟨b',hb',ls',hl',rfl,_⟩ := step'
      cases Option.some.inj (hb.symm.trans hb')
      cases Option.some.inj (hl.symm.trans hl')
      exact ⟨ls,u,w,rfl,rfl⟩
    cases i <;> cases extra
    simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff] at step
    obtain ⟨_,_,h⟩ := step
    exact (hit.no_meet h).elim

end Lachesis.SpeculativeTree.Fine
