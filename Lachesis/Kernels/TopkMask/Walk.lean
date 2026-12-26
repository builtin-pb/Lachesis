import Kernels.TopkMask.Code
import Proofs.Kit.Ordinary

/-! # Following the text through speculative records

An issued record may be the model's response to an instruction without
a step. The simulation supplies a step all the way to exit, including
after a failed warp shuffle. The only point where the first simulation
can lose the thread is an incorrect parameter value. A prefix ending
at a stall may indeed have such a record, but cannot have completed
it, or any subsequent event of the thread. -/

namespace Lachesis.TopkMask
open Flow

variable {L Q T : Type} {e : Env Nat L} {s z : State} {P : Plan L Q T}
    {rs : List (StepOut L)} {n : Nat} {q : Q}

private theorem run_front (h : Issues e s rs z) :
    ∃ pre post u, rs = pre ++ post ∧ Run e s pre u ∧
      ((post = [] ∧ u = z) ∨ Prog.NoStep e u) := by
  induction rs generalizing s with
  | nil =>
    exact ⟨[], [], s, rfl, rfl, .inl ⟨rfl, Eq.symm h⟩⟩
  | cons r rs ih =>
    obtain ⟨w, hv | hf, h⟩ := h
    · obtain ⟨pre, post, u, rfl, hi, he⟩ := ih h
      exact ⟨r :: pre, post, u, rfl, ⟨w, hv, hi⟩, he⟩
    · exact ⟨[], r :: rs, s, rfl, rfl, .inr hf.noStep⟩

/-- All the issued records are on the path and bounded, unless the
plan stops on the next record. Both claims apply even to a path
containing a failed rendezvous. -/
theorem walk (sim : Flow.Sim e (fun _ _ => True) P n s q)
    (ends : ∀ q z, P.ends q z → Exited e z) (h : Issues e s rs z) :
    ∃ pre post tags m q', rs = pre ++ post ∧ pre.length ≤ n ∧
      P.Path s.meets q pre tags m q' ∧
      ((post = [] ∧ Run e s pre z ∧ ((∃ r y, Valid e z r y) ∨ P.ends q' z)) ∨
        pre.length < n ∧ ∃ r tail tg, post = r :: tail ∧ P.stops m q' r tg) := by
  obtain ⟨front, tail, u, rfl, run, stop⟩ := run_front h
  obtain ⟨pre, post, tags, m, q', rfl, bound, path, hdone⟩ :=
    sim.follow (runP_of (fun _ _ => trivial) run)
  refine ⟨pre, post ++ tail, tags, m, q', List.append_assoc .., bound, path, ?_⟩
  rcases hdone with ⟨rfl, more⟩ | ⟨lt, r, rest, tg, rfl, bad⟩
  · rcases stop with ⟨rfl, rfl⟩ | stuck
    · exact .inl ⟨rfl, by simpa using run, more⟩
    · exfalso
      rcases more with ⟨r, y, hv⟩ | hx
      · exact stuck.2 r y hv
      · exact stuck.1 (ends _ _ hx)
  · exact .inr ⟨lt, r, rest ++ tail, tg, rfl, bad⟩

end Lachesis.TopkMask
#print axioms Lachesis.TopkMask.walk
