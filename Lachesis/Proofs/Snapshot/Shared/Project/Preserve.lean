import Proofs.Snapshot.Shared.Project.Passage

/-! # Carry a register tuple up to any earlier cut -/
namespace Lachesis.Project
open Flow

variable {L : Type} [DecidableEq L] {e : Env Nat L} {rs : List (StepOut L)}
  {x : Trace e rs} {i j k a b : Nat} {ds : List Nat}

theorem intact.carry (ok : intact a b ds e.code)
    (pc : i ≤ rs.length → a ≤ (x.st i).pc)
    (before : ∀ k, i ≤ k → k < j → k ≤ rs.length → (x.st k).pc < b)
    (le : i ≤ j) (live : j ≤ rs.length) :
    a ≤ (x.st j).pc ∧ ∀ d ∈ ds, (x.st j).regs d = (x.st i).regs d := by
  induction j,le using Nat.le_induction with
  | base => exact ⟨pc live,fun _ _ => rfl⟩
  | succ j lo ih =>
    obtain ⟨here,kept⟩ := ih (fun k hk lt ok => before k hk (by omega) ok) (by omega)
    obtain ⟨next,steady⟩ := intact.step ok here (before j lo (by omega) (by omega))
      (x.step (List.getElem?_eq_getElem (show j < rs.length from live)))
    exact ⟨next.1,fun d hd => (steady d hd).trans (kept d hd)⟩

omit [DecidableEq L] in
theorem Trace.Passage.first (part : x.Passage i j a b) (other : x.Passage i k a b)
    (live : k ≤ rs.length) : j = k := by
  rcases lt_trichotomy j k with lt|eq|gt
  · exact False.elim ((other.inside part.le lt (lt.le.trans live)).2.ne (part.endAt (lt.le.trans live)))
  · exact eq
  exact False.elim ((part.inside other.le gt live).2.ne (other.endAt live))

end Lachesis.Project
