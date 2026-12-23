import Proofs.Snapshot.Fp8Gemm.CLC.Ledger
import Proofs.Snapshot.Fp8Gemm.Reader.Order

/-! # Positions at a slot cannot alias across visits -/
namespace Lachesis.Gemm.CLC
open Front Project Flow Scheduler Reader

variable {ℓ : KLaunch} {a b c : Nat} {E : Type}
  {runs : Thread ℓ → List (StepOut Loc)}
  {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {u : Fin ℓ.nctas} {l : Fin 32}
  {x : Actor} {n i j : Nat}
variable {h : Host ℓ program a b c} (v : View h runs G) (u : Fin ℓ.nctas)
  {e q : E} {m : Nat} {w : Key} {z : Member}
local notation "B" => fun x => v.book (place h u x)

theorem check_increases (l : Fin 32) (lt : i < j) (hj : j ≤ (B (manager l)).last+2) :
    checkAt v u l i < checkAt v u l j := by
  let n := (B (manager l)).last
  have mono : StrictMono (begin v u l) := pos_inc _ _
  change j ≤ n+2 at hj
  unfold checkAt
  change (if i ≤ n then _ else begin v u l (n+1) + (if i = n+1 then 5 else 14)) <
    (if j ≤ n then _ else begin v u l (n+1) + (if j = n+1 then 5 else 14))
  have sep : begin v u l n + 15 < begin v u l (n+1) := by
    unfold begin
    rw [pos_succ]
    unfold Scheduler.span
    split <;> omega
  have later := mono lt
  by_cases le : i ≤ n
  · have initial := mono.monotone le
    split_ifs <;> omega
  split_ifs <;> omega

theorem ordinal {z' : Member} {ch : Channel}
    (a : payment v u ch i z e) (b : payment v u ch j z' e) :
    i = j ∧ z = z' := by
  cases ch <;> cases z <;> cases z' <;>
    simp only [payment,prepare,notify,returnAt] at a b
  · have eq := (Name.own.inj (a.2.symm.trans b.2)).2.1
    exact ⟨(pos_inc _ _).injective (Nat.add_right_cancel eq),rfl⟩
  · cases a.2.symm.trans b.2
  · cases a.2.symm.trans b.2
  · have eq := (Name.unit.inj (a.2.symm.trans b.2)).2.1
    exact ⟨(pos_inc _ _).injective (Nat.add_right_cancel eq),rfl⟩
  · obtain ⟨same,idx,_⟩ := Name.own.inj (a.2.2.symm.trans b.2.2)
    cases place_inj h u same
    exact ⟨(v.lane u a.1).unique a.2.1 b.2.1 idx,rfl⟩

theorem label {z' : Member} (p : (ledger v u).Post w n z e) (q : (ledger v u).Post w m z' e) :
    n = m ∧ z = z' := by
  have eq := ordinal v u (ch := w.1) (i := turn w.2 n) (j := turn w.2 m)
    (z := z) (z' := z') (e := e) p.2 q.2
  exact ⟨turn_inj _ eq.1,eq.2⟩

end Lachesis.Gemm.CLC
