import Proofs.Snapshot.Fp8Gemm.Permit.Account
import Proofs.Snapshot.Shared.Project.Pending

/-! # The payment pinned by each pending test -/
namespace Lachesis.Gemm.Permit
open Front Project Flow Scheduler Reader

variable {ℓ : KLaunch} {a b c : Nat} {h : Host ℓ program a b c}
  {x : Actor} {n i k : Nat} {l : Fin 32} {s : Fin 2}
  {C : Stall (ℓ.prog program)}
  (v : View h C.runs C.H) (u : Fin ℓ.nctas)
  (aligned : v.name = C.label)

local notation "T" => place h u
local notation "B" => fun x => v.book (place h u x)

open CLC (turn)
variable {d : Side}

include aligned in
theorem need (hi : turn s n ≤ (B (writer (other d) l)).last)
    (pause : C.Waiting (T (writer (other d) l)) (probe v u (other d) l (turn s n))) :
    ∃ k < n+due d, (ledger v u).Missing (d,s) k := by
  have row := waiting v u (d := other d) (l := l) (s := s) (n := n) hi
  rw [invol] at row
  apply C.owed (projects v u) (d := size) rfl ((account v u).object_at) pause row
  intro no
  refine (matched v u).reserve (i := l) (Q := read v u (other d) l (turn s n))
    (Finset.mem_univ _) (fun _ p => cross v u p l) ?_
  rintro ⟨q,seen⟩
  exact no ⟨q,aligned ▸ seen.2⟩

end Lachesis.Gemm.Permit
