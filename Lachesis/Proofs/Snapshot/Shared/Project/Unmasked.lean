import Proofs.Snapshot.Shared.Project.Score
import Proofs.Snapshot.Shared.Project.Edge

/-! # Short unmasked paths, including dispatch branches -/
namespace Lachesis.Project.Trace
open Flow

def unmaskedFor (code : List Line) : Nat → Nat → Bool
  | 0, _ => true
  | n+1,p => code[p]?.any fun (g,o) =>
      o.mask.isNone && edges (unmaskedFor code n) code.length p g o

variable {L : Type} [DecidableEq L] {e : Env Nat L} {rs : List (StepOut L)}
  {x : Trace e rs} {a p n : Nat}

theorem Score.unmasked (test : unmaskedFor e.code n p)
    (pc : a < rs.length → (x.st a).pc = p) : x.Score a (a+n) [] := by
  refine Score.skip (Nat.le_add_right ..) ?_
  intro i le b live
  induction n generalizing a p with
  | zero => omega
  | succ n ih =>
    obtain ⟨⟨g,o⟩,line,test⟩ := (Option.any_eq_true _ _).mp test
    obtain ⟨clear,next⟩ := Bool.and_eq_true_iff.mp test
    have entry := pc (le.trans_lt live)
    rcases le.eq_or_lt with rfl|lt
    · simp [meeting,entry,line,Option.isNone_iff_eq_none.mp clear]
    have row := x.step (List.getElem?_eq_getElem (lt.trans live))
    rw [← entry] at next line
    exact ih (a := a+1) (row.edge line (test:=unmaskedFor e.code n) next)
      (fun _ => rfl) lt (by omega)

end Lachesis.Project.Trace
