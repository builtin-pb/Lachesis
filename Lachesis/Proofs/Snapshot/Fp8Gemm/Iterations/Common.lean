import Proofs.Snapshot.Fp8Gemm.CLC.Bound
import Proofs.Snapshot.Fp8Gemm.Reader.Coordinates

/-! # Extend visible visits to the common number of assignments -/
namespace Lachesis.Gemm.Iterations
open Front Project Flow Scheduler Reader

variable {ℓ : KLaunch} {a b c : Nat} {E : Type}
  {runs : Thread ℓ → List (StepOut Loc)}
  {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {u : Fin ℓ.nctas} {t : Thread ℓ}
  {x : Actor} {n i k : Nat}

variable {h : Host ℓ program a b c} (v : View h runs G)
local notation "X" => v.run t
local notation "L" => List.length (runs t)
local notation "A" => v.head t

variable {d : Client} {stream : Flow.Barriers.Mailbox.Stream}

/-- The number of assignments can differ from the local final index.
Only work whose branch has issued commits to the same continuation. -/
def AlignedTurns (v : View h runs G) (t : Thread ℓ) (n : Nat) : Prop :=
  ∀ i ≤ (v.book t).last, v.head t (i+1) ≤ (runs t).length →
    (i = (v.book t).last ↔ i = n)

theorem common (sch : (ℓ.prog program).Scheduled runs)
    (all : Total (ℓ.prog program) runs v.name)
    (D : CLC.Responses v u stream) (cluster : InCluster ℓ u t)
    (role : View.assigned t d) : AlignedTurns v t stream.extra := by
  obtain ⟨x,rfl⟩ := place_covers h cluster
  have hx := role.reader
  intro i le bound
  have before := (v.answer_span _ role le ((v.lower _ _).trans bound)).2
  obtain ⟨_,ack⟩ := CLC.acknowledged v u all hx le (before.trans_le bound)
  obtain ⟨_,read⟩ := CLC.ack_load v u ack
  exact (D.agrees sch read).2.2

variable {v}
theorem AlignedTurns.short (s : AlignedTurns v t n)
    (hi : i ≤ n) (past : (v.book t).last < i) : L < A i := by
  by_contra! le
  have bound := ((v.grows t).monotone past).trans le
  have := (s _ le_rfl bound).mp rfl
  omega

theorem AlignedTurns.endAt (s : AlignedTurns v t n) (role : View.assigned t d)
    (pos : v.entry t ≤ k) (live : k ≤ L)
    (lo : (Reader.sites d).header ≤ ((X).st k).pc)
    (hi : ((X).st k).pc ≤ (Reader.sites d).branch) :
    k < A (n+1) := by
  obtain ⟨i,bound,first,last⟩ := v.segment t role pos live lo hi
  rcases le_or_gt i n with small|late
  · exact last.trans_le ((v.grows t).monotone (Nat.succ_le_succ small))
  have earlier : A (n+1) ≤ L := ((v.grows t).monotone late).trans (first.trans live)
  have := (s n (by omega) earlier).mpr rfl
  omega

end Lachesis.Gemm.Iterations
