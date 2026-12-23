import Proofs.Snapshot.Fp8Gemm.Reader.Journal

/-! # Ordering candidate positions in a lane's history -/

namespace Lachesis.Gemm.Reader.Journal.Receives
open Front Project
variable {e : Env Nat Loc} {rs : List (StepOut Loc)} {x : Trace e rs}
  {r i j : Nat} {w : Journal} (p : w.Receives x r)
include p

theorem separated (lt : i < j) (hj : j ≤ w.last) : w.ack i < w.wake j := by
  induction j with
  | zero => omega
  | succ j ih =>
    have step := p.next j (by omega)
    rcases (Nat.le_of_lt_succ lt).eq_or_lt with rfl | earlier
    · exact step
    exact (ih earlier (by omega)).trans (by unfold ack release at step; omega)

theorem strict (lt : i < j) (hj : j ≤ w.last) : w.wake i < w.wake j ∧ w.ack i < w.ack j := by
  have := p.separated lt hj
  unfold ack release at *
  omega

theorem unique (hi : i ≤ w.last) (hj : j ≤ w.last) (eq : w.ack i = w.ack j) :
    i = j := by
  rcases lt_trichotomy i j with h|h|h
  · exact ((p.strict h hj).2.ne eq).elim
  · exact h
  exact ((p.strict h hi).2.ne eq.symm).elim

end Lachesis.Gemm.Reader.Journal.Receives
