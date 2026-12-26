import Kernels.TopkMask.Code
import Kernels.TopkMask.RangeLaunch

/-! # Entry to the plan

All calls start with the three special registers. Call zero starts at
the first parameter load. Each subsequent call waits for its predecessor
and branches to that same line, without changing a register. -/

namespace Lachesis.TopkMask
open Front Flow

variable {S : Launches} {Q T : Type}

def entryRegs (t : S.Thread) : Regs :=
  [(0, t.2.1.val), (1, t.2.2.val), (2, 3 * groups S.launches[t.1].ℓ)]

namespace History
variable (H : History S)
include H

theorem at_start (t : S.Thread) :
    Flow.At (fun _ => True) (S.prog.env t).start (if t.1.val = 0 then 0 else Site.length) 0 (entryRegs t) := by
  refine ⟨H.start t, rfl, ?_, trivial⟩
  intro x v hv
  rw [H.initial]
  rcases x with _ | _ | _ | x
  · exact hv
  · exact hv
  · exact hv
  · simp [entryRegs, List.lookup_cons] at hv

variable {P : Plan (Option Nat × Loc) Q T} {t : S.Thread} {q q' : Q} {n : Nat}

theorem entry_go {m : Nat} {b : Regs} (later : 0 < t.1.val)
    (edge : ∃ tg, P.does m q ⟨[[.asyncWait .start]], []⟩ tg m q')
    (body : Go (S.prog.env t) (fun _ _ => True) P (fun _ => True) n 0 m b q') :
    Go (S.prog.env t) (fun _ _ => True) P (fun _ => True) (n + 2) Site.length m b q := by
  let line := fun i : Nat => ((S.prog.env t).code[i]?).getD (none, .exit)
  have code := H.code t
  rw [ite_eq_right (Nat.ne_of_gt later)] at code
  have len : (S.prog.env t).code.length = (Site.length+2) := by rw [code, List.length_append, body_length]; rfl
  have h : OfText (S.prog.env t) line (Site.length+2) 0 := by
    refine ⟨fun {i} hi => ?_, H.window t⟩
    have lt : i < (S.prog.env t).code.length := by rw [len]; exact Nat.blt_eq.mp hi
    unfold line
    rw [List.getElem?_eq_getElem lt]; rfl
  have jump : line (Site.length+1) = (none, .bra 0) := by
    unfold line
    rw [code, List.getElem?_append_right (show text.program.body.length ≤ (Site.length+1) by rw [body_length]; decide), body_length]
    rfl
  have wait : line Site.length = (none, .asyncWait .start) := by
    unfold line
    rw [code, List.getElem?_append_right (show text.program.body.length ≤ Site.length by rw [body_length]), body_length]
    rfl
  obtain ⟨tg, hd⟩ := edge
  refine Flow.Go.step h rfl wait (fun _ _ => ⟨.all, .all, _, _, rfl⟩) ?_
  rintro s r z hs ⟨_, _, hv⟩ _
  cases hv
  rw [show s.adv.meets = m from hs.mt]
  exact .inl ⟨tg, q', (Site.length+1), b, _, hd, hs.next, Flow.Go.jump h rfl jump body⟩

theorem initial_sim (first : t.1.val = 0 → q = q')
    (later : 0 < t.1.val → ∃ tg, P.does 0 q ⟨[[.asyncWait .start]], []⟩ tg 0 q')
    (body : Go (S.prog.env t) (fun _ _ => True) P (fun _ => True) n 0 0 (entryRegs t) q') :
    Sim (S.prog.env t) (fun _ _ => True) P (n + 2) (S.prog.env t).start q := by
  have hs := H.at_start t
  by_cases h : t.1.val = 0
  · rw [ite_eq_left h] at hs
    rw [first h]
    exact (body.mono (by omega)) _ hs
  · rw [ite_eq_right h] at hs
    have ht := Nat.pos_of_ne_zero h
    exact (H.entry_go ht (later ht) body) _ hs

end History
end Lachesis.TopkMask
#print axioms Lachesis.TopkMask.History.initial_sim
