import Kernels.TopkMask.LaneBarRun

/-! # What must be shown about a stopped launch

Choose an unfinished launch with every earlier launch ended. Its
threads have either ended or reached their first wait. Later launches
have done nothing. It suffices that among this launch's waits, each
least-ranked wait would answer at the values left by the done events.
-/

namespace Lachesis.TopkMask.Lane
open Front Exec
variable {S : Launches}

def Progress (hc : Contract S [text.program]) (ha : S.Admits [text.program]) : Prop :=
  ∀ {runs} {E : Type}
    {X : Exec (ids S.Thread (Nat × Nat) (Nat × Nat) (Option Nat × Loc) S.host) E}
    {D : E → Prop} {R : Nat × Nat → Prop}
    {G : Exec (ids S.Thread (Nat × Nat) (Nat × Nat) (Option Nat × Loc) S.host) {e // D e}}
    (hi : S.prog.Runs runs) (hx : S.prog.Executes runs X)
    (hang : X.HangAt D R) (hp : X.RestrictsTo D G) (ok : G.Admitted),
    let H := History.done hc ha hi hx hang hp ok
    ¬H.X.Failed → ∀ κ : Fin S.launches.length,
      (∀ t : S.Thread, t.1.val < κ.val → X.Ended D t) →
      (∀ t : S.Thread, κ.val < t.1.val → ∀ e, X.thOf e = some t → ¬D e) →
      (∀ t : S.Thread, t.1 = κ →
        X.Ended D t ∨ ∃ b, X.WaitsAt D b ∧ X.thOf b = some t) →
      ∃ rank : E → Nat, ∀ b, ∀ t : S.Thread,
        t.1 = κ → X.WaitsAt D b → X.thOf b = some t →
        (∀ b', ∀ u : S.Thread, u.1 = κ → X.WaitsAt D b' → X.thOf b' = some u →
          rank b ≤ rank b') → ¬X.Blocked D G b

end Lachesis.TopkMask.Lane
