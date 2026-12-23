import Proofs.Kit.Barriers.Continue.Writes
import Proofs.Kit.Barriers.Description

/-! # All executed control flow, including the final state of a partial run -/

namespace Lachesis.Flow.Barriers.Operands

open Front Exec.Protocol

variable {sites : Array Site} {d : KDecoded} {ℓ : KLaunch}
  {t : Fin ℓ.nctas × Fin ℓ.nthreads} {s s' : State} {r : StepOut Loc}
  {Q : Type} [DecidableEq Q] {desc : Description Q} {plan : Schedule Q LocalWord Nat}

private theorem advance (ready : desc.Evidence d plan) (ok : check d sites)
    (step : Valid ((ℓ.prog d).env t) s r s') (proper : s'.fault = false)
    (present : Holds sites s) :
    Exited ((ℓ.prog d).env t) s' ∨ Holds sites s' := by
  obtain ⟨clean,g,i,atPc,F⟩ := Warp.stepFacts step
  have found : d.body[s.pc]? = some (g,i) := atPc
  obtain ⟨u,dom⟩ := ready.supports (List.mem_of_getElem? found)
  have good : line sites d.body.length s.pc (g,i) :=
    List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 _ (List.mk_mem_zipIdx_iff_getElem?.mpr found)
  rcases Warp.nextPc_mem (F.pc proper) with edge|last
  · right
    intro x hx
    have reads := (available (e := (ℓ.prog d).env t) good present).1
    have onEdge := List.all_eq_true.mp (Bool.and_eq_true_iff.mp good).2 _ edge
    have h := List.all_eq_true.mp (Bool.and_eq_true_iff.mp onEdge).2 x (by simpa using hx)
    simp only [Bool.or_eq_true,Bool.and_eq_true,Std.HashSet.contains_iff_mem,
      Option.isNone_iff_eq_none,List.contains_iff_mem] at h
    obtain ⟨b,hb⟩ := Option.isSome_iff_exists.mp reads
    cases b
    · have prev := ((skip atPc hb clean).2 _ _ step).2
      rw [prev]
      apply present
      rcases h with before|⟨rfl,_⟩
      · exact before
      cases hb
    by_cases hit : x ∈ Instr.dsts i
    · exact written dom (took atPc hb clean step) proper hit
    rw [F.regs proper x hit]
    exact present x (h.resolve_right fun b => hit b.2)
  left
  simp [Exited,last]

theorem follows {rs : List (StepOut Loc)} (ready : desc.Evidence d plan) (ok : check d sites)
    (live : Exited ((ℓ.prog d).env t) s ∨ Holds sites s) (run : Run ((ℓ.prog d).env t) s rs s')
    (proper : s'.fault = false) : Exited ((ℓ.prog d).env t) s' ∨ Holds sites s' := by
  induction rs generalizing s with
  | nil => rwa [show s' = s from run]
  | cons a rs ih =>
    obtain ⟨mid,step,tail⟩ := run
    obtain ⟨_,_,_,line,_⟩ := Warp.stepFacts step
    have clean : mid.fault = false := by
      cases rs with
      | nil => rw [←show s' = mid from tail,proper]
      | cons => exact (Warp.stepFacts tail.choose_spec.1).1
    exact ih (advance ready ok step clean (live.resolve_left (by unfold Exited; simp [line]))) tail

theorem atEnd {rs : List (StepOut Loc)} {g i}
    (ready : desc.Evidence d plan) (ok : check d sites)
    (run : Run ((ℓ.prog d).env t) ((ℓ.prog d).env t).start rs s)
    (proper : s.fault = false) (atPc : d.body[s.pc]? = some (g,i)) :
    Available ((ℓ.prog d).env t) s g i := by
  have h : line sites d.body.length s.pc (g,i) :=
    List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 _ (List.mk_mem_zipIdx_iff_getElem?.mpr atPc)
  apply available h
  apply (follows ready ok (.inr (initial ok t)) run proper).resolve_left
  change d.body[s.pc]? ≠ none
  simp [atPc]

end Lachesis.Flow.Barriers.Operands
