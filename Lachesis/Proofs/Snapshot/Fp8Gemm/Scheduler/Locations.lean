import Proofs.Snapshot.Fp8Gemm.Scheduler.Filter

/-! # All writes by a scheduling lane -/

namespace Lachesis.Gemm.Scheduler

open Project Flow Front

def delay (l : Nat) := if (duty l).leads then 56 else 52

variable {e : Env Nat Loc} {rs : List (StepOut Loc)} {x : Trace e rs}
  {p l n k : Nat} {v : Nat → Nat} {out : StepOut Loc} {addr : Loc}

theorem locations (l m raw b : Nat) :
    Project.positions Request.changes b (request (duty l) l m raw (raw.testBit 64)) =
      [b+10] ++ (if (duty l).arm then [b+21] else []) ++
        (if (duty l).leads then [b+26] else []) ++ [b+delay l] := by
  unfold delay
  cases duty l <;> cases raw.testBit 64 <;> rfl

theorem Schedule.changes (s : Schedule x p l n v) (lo : p ≤ k) (atK : rs[k]? = some out)
    (hit : Touch out addr true) :
    ∃ m ≤ n, k = pos p l m+10 ∨
      ((duty l).arm ∧ k = pos p l m+21) ∨
      ((duty l).leads ∧ k = pos p l m+26) ∨ k = pos p l m+delay l := by
  have active : out ≠ ⟨[[.exit]],[]⟩ := by
    rintro rfl
    rcases hit with ⟨hs,he,_⟩ | ⟨hu,_⟩
    · cases List.mem_singleton.mp hs
      cases List.mem_singleton.mp he
    contradiction
  rcases s.filter lo atK hit.not_empty active hit.changes with ⟨m,le,live⟩ | bad
  · rw [locations] at live
    refine ⟨m,le,?_⟩
    cases ha : (duty l).arm <;> cases hl : (duty l).leads <;>
      simpa [ha,hl,or_assoc] using live
  contradiction

theorem Schedule.complete (s : Schedule x p l n v) (le : p ≤ rs.length)
    (done : Exited e (x.st rs.length)) :
    pos p l (n+1)+16 < rs.length := by
  by_contra! short
  have bad : ¬Ready e (x.st rs.length) := by
    rintro ⟨_,_,valid⟩
    unfold Valid at valid
    rw [show e.code[(x.st rs.length).pc]? = none from done] at valid
    contradiction
  by_cases head : rs.length < p+8
  · exact bad (s.beginning.ready le head le_rfl)
  by_cases loop : rs.length < pos p l (n+1)
  · have someTurn : ∃ m, rs.length < pos p l (m+1) := ⟨n,loop⟩
    let m := Nat.find someTurn
    have lower : pos p l m ≤ rs.length := by
      cases eq : m with
      | zero => simpa [pos] using le_of_not_gt head
      | succ j => exact le_of_not_gt (Nat.find_min someTurn (show j < m by omega))
    apply bad ((s.visits m (Nat.find_min' someTurn loop)).ready lower _ le_rfl)
    change rs.length < pos p l m + (round e l m (v m)).length
    rw [length,← pos_succ]
    exact Nat.find_spec someTurn
  apply bad
  rcases short.eq_or_lt with eq | lt
  · exact eq.symm ▸ s.exit.enabled (by omega)
  exact s.last.ready (by omega) lt le_rfl

end Lachesis.Gemm.Scheduler
