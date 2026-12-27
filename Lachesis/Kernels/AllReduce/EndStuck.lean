import Kernels.AllReduce.OrderHangAligned
import Kernels.AllReduce.EndExit

/-! # Trying the failure-only continuation

A line with no valid step may fail with no other events. Keep this choice at the endpoint of the thread being tested. This avoids assuming the values of unset operands or the presence of a shuffle partner past the execution. -/

namespace Lachesis.AllReduce.Stall
open Front Exec Lachesis.Flow

variable {S : Launches} {C : Calls} (σ : Stall S C) {t : S.Thread} {z : State}

theorem stuck (present : σ.H.Present t)
    (run : Run (S.prog.env t) (S.prog.env t).start (σ.H.runs t) z)
    (live : ¬Exited (S.prog.env t) z) (stop : ∀ r y, ¬Valid (S.prog.env t) z r y) :
    ∃ P : σ.H.Prefix t, ¬Exited (S.prog.env t) (P.state P.cut) ∧
      P.recd P.cut = ⟨[[.fail]],[]⟩ := by
  have good : ∀ r ∈ σ.H.runs t, Follows (S:=S) t.1 r := by
    intro r mem
    obtain ⟨i,hi,eq⟩ := List.mem_iff_getElem.mp mem
    have h := (List.getElem?_eq_getElem hi).trans (congrArg some eq)
    refine ⟨History.Prefix.supplied_at h present,?_⟩
    rintro l x ins rfl
    obtain ⟨e,he⟩ := present (i := i) (k := 1) (j := 0) (x := .fail) (by rw [ownAt,h]; rfl)
    exact σ.clean ⟨_,_,_,_,he⟩
  have err : ∃ w, Next (S.prog.env t) z ⟨[[.fail]],[]⟩ w := by
    cases line : (S.prog.env t).code[z.pc]? with
    | none => exact (live line).elim
    | some gi =>
      obtain ⟨g,i⟩ := gi
      exact ⟨_,.inr (.error (.all 0) line stop)⟩
  obtain ⟨T,start,last,right,get⟩ := Track.extend run.issues good (some ⟨[[.fail]],[]⟩)
    (by rintro _ h; cases h; exact err)
  have recd := (right _ rfl).resolve_right (fun ⟨_,v⟩ => stop _ _ v)
  refine ⟨⟨T,_,le_rfl,start,?_,?_,⟨z,?_⟩,?_,?_⟩,?_,recd⟩
  · intro j hj
    have h := List.getElem?_eq_getElem hj
    rw [(get h).1]
    exact h
  · intro j hj
    have hn := (get (List.getElem?_eq_getElem hj)).2
    intro he
    rcases hn with hv|hf
    · unfold Valid at hv
      rw [show (S.prog.env t).code[_]? = none from he] at hv
      exact hv
    · exact hf.noStep.1 he
  · rw [last,List.drop_length]
    rfl
  · simp
  · simp
  · exact last.symm ▸ live

end Lachesis.AllReduce.Stall
