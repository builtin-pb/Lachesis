import Kernels.FA4SplitContext.StartFull

/-! # All setup actions precede a pending wait -/
namespace Lachesis.FA4SplitContext.Tile
open Front Flow Prepare Exec
open Dispatch (Location Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {i k : Nat} {z : State} {σ : Stall c S p f a} {b : σ.E} {y : Ev Location}

theorem startup_prefix (Q : SetupPath σ.H t z)
    (done : Q.done = startup c f t (t.2.2.val/32)) :
    Nonempty (Along 0 (startup c f t (t.2.2.val/32))
      ((σ.H.runs t).take Q.pre.length)) := by
  have link : (σ.H.runs t).take Q.pre.length = Q.pre := by
    simpa only [List.take_append_of_le_length le_rfl,List.take_length]
      using congrArg (List.take Q.pre.length) Q.steps_eq
  exact ⟨Eq.mp (congrArg₂ (Along 0) done link.symm) Q.along⟩

theorem startup_reached (rnd : σ.Round 1) (ht : t.1.val=1)
    (wait : σ.Waiting t b) (ev : σ.X.ev b = .own t (t,i) k y) :
    ∃ a ≤ i, Nonempty (Along 0 (startup c f t (t.2.2.val/32)) ((σ.H.runs t).take a)) := by
  obtain ⟨_,⟨Q⟩⟩ := setupPath σ.H ht
  have lt := Start.after rnd ht wait ev Q
  exact ⟨_,lt.le,startup_prefix Q (Start.beyond ht wait ev lt)⟩

end Lachesis.FA4SplitContext.Tile
#print axioms Lachesis.FA4SplitContext.Tile.startup_reached
