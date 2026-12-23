import Proofs.Snapshot.Shared.Project.Positions
import Proofs.Snapshot.Fp8Gemm.Scheduler.Schedule

/-! # Inverting the path by an observable property of a record -/
namespace Lachesis.Gemm.Scheduler
open Front Project Flow

variable {e : Env Nat Loc} {rs : List (StepOut Loc)} {x : Trace e rs}
  {p l n k : Nat} {v : Nat → Nat} {out : StepOut Loc}

theorem Schedule.filter (s : Schedule x p l n v) (lo : p ≤ k)
    (row : rs[k]? = some out) (live : out ≠ ⟨[],[]⟩) (active : out ≠ ⟨[[.exit]],[]⟩)
    {test : Request Nat → Bool}
    (select : ∀ q, q.Record e out (x.st (k+1)) → test q) :
    (∃ m ≤ n, k ∈ Project.positions test (pos p l m) (request (duty l) l m (v m) ((v m).testBit 64))) ∨
    k ∈ Project.positions test (pos p l (n+1)) (trailing (n+1)) := by
  by_cases early : k < p+8
  · have bad := s.beginning.position lo early row live select
    contradiction
  by_cases middle : k < pos p l (n+1)
  · have someTurn : ∃ m, k < pos p l (m+1) := ⟨n,middle⟩
    let m := Nat.find someTurn
    have le : m ≤ n := Nat.find_min' someTurn middle
    have lower : pos p l m ≤ k := by
      cases eq : m with
      | zero => simpa [pos] using le_of_not_gt early
      | succ j => exact le_of_not_gt (Nat.find_min someTurn (show j < m by omega))
    have upper : k < pos p l m + (round e l m (v m)).length := by
      rw [length,← pos_succ]
      exact Nat.find_spec someTurn
    exact .inl ⟨m,le,(s.visits _ le).position lower upper row live select⟩
  by_cases late : k < pos p l (n+1)+16
  · exact .inr (s.last.position (by omega) late row live select)
  have len := (List.getElem?_eq_some_iff.mp row).choose
  have endAt := s.exit.limit
  have eq : k = pos p l (n+1)+16 := by omega
  rw [eq,(s.exit.last (by omega)).1] at row
  exact (active (Option.some.inj row.symm)).elim

end Lachesis.Gemm.Scheduler
