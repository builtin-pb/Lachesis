import Proofs.Snapshot.Fp8Gemm.CLC.Unique
import Proofs.Snapshot.Fp8Gemm.Scheduler.Request
import Proofs.Snapshot.Shared.Project.Query

/-! # Parity operands at ordinary and drain waits -/
namespace Lachesis.Gemm.CLC
open Front Project Flow Scheduler Reader

variable {ℓ : KLaunch} {a b c : Nat} {E : Type}
  {runs : Thread ℓ → List (StepOut Loc)}
  {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {u : Fin ℓ.nctas} {t : Thread ℓ} {l : Fin 32}
  {x : Actor} {n i : Nat}
variable {h : Host ℓ program a b c} (v : View h runs G) (u : Fin ℓ.nctas)
  {s : Fin 2}
local notation "T" => place h u
local notation "B" => fun x => v.book (place h u x)
local notation "S" => fun l => place h u (manager l)

theorem reader_wait (hx : x ∈ readers) (hi : turn s n ≤ (B x).last) :
    Query (runs (T x)) ((B x).wake (turn s n))
      (location ℓ u (.full x.1.1,s)) ((n+1)%2 == 0) := by
  apply ((v.lane u hx).wait _ hi).query
  · have hbar := h.barrier (u := (T x).1) (t := (T x).2) (off := Scheduler.word 208 (turn s n))
      layout .here (by unfold Scheduler.word slot; omega) (by unfold Scheduler.word; omega)
    rw [place_rank] at hbar
    refine hbar.trans ?_
    simp only [location,offset,atRank,Scheduler.word,slot_turn]
    rfl
  apply Bool.eq_iff_iff.mpr
  simp only [Phase.odd,phase,turn,beq_iff_eq]
  omega

theorem check_op (hl : i ≤ (B (manager l)).last+2) :
    ∃ strength scope, (v.run (S l)).Says (checkAt v u l i)
      (.wait strength scope (localAt 224 i) (Scheduler.credit i)) := by
  have sch := (v.schedule u l).1
  let n := (B (manager l)).last
  change i ≤ n+2 at hl
  dsimp only [checkAt]
  split
  · rename_i hi
    exact ⟨_,_,(sch.sends hi).reuse⟩
  rename_i earlier
  split
  · rename_i first
    rw [first]
    exact ⟨_,_,sch.drain.1⟩
  rename_i second
  rw [show i = n+2 by change ¬i ≤ n at earlier; change ¬i = n+1 at second; omega]
  exact ⟨_,_,sch.drain.2⟩

theorem credit_wait (hl : turn s n ≤ (B (manager l)).last+2) :
    Query (runs (S l)) (checkAt v u l (turn s n)) (location ℓ u (.returns,s)) (n%2 == 0) := by
  obtain ⟨d,scope,actual⟩ := check_op v u hl
  apply actual.query
  · have root : ℓ.clusters.rank (S l).1 = 0 := place_rank h u (manager l)
    have hbar := localWord h root (t := (S l).2) (tag := 224) (turn s n) (by decide) (by decide)
    refine hbar.trans ?_
    simp only [location,offset,atRank,Scheduler.word,slot_turn]
    rfl
  apply Bool.eq_iff_iff.mpr
  simp only [Phase.odd,Scheduler.credit,phase,turn,beq_iff_eq]
  omega

end Lachesis.Gemm.CLC
