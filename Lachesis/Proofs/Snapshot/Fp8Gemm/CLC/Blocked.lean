import Proofs.Snapshot.Fp8Gemm.CLC.Bound
import Proofs.Snapshot.Shared.Project.Pending

/-! # The two reasons a dispatch wait can stop -/
namespace Lachesis.Gemm.CLC
open Front Project Flow Scheduler Reader

variable {ℓ : KLaunch} {a b c : Nat} {h : Host ℓ program a b c}
  {x : Actor} {n i k : Nat} {l : Fin 32} {s : Fin 2}
  {t : Thread ℓ} {C : Stall (ℓ.prog program)}
  (v : View h C.runs C.H) (u : Fin ℓ.nctas)
  (aligned : v.name = C.label)

local notation "T" => place h u
local notation "B" => fun x => v.book (place h u x)
local notation "S" => fun l => place h u (manager l)

include aligned in
/-- A reader needs the expected reply or an earlier one on the same slot. -/
theorem need_reply (hx : x ∈ readers) (hi : turn s n ≤ (B x).last)
    (wait : C.Waiting (T x) ((B x).wake (turn s n))) :
    ∃ k ≤ n, (ledger v u).Missing (.full x.1.1,s) k := by
  simp only [← Nat.lt_succ_iff]
  apply C.owed (projects v u) (d := size (.full x.1.1)) rfl
    ((account v u).object_at) wait (reader_wait v u hx hi)
  intro no
  refine (matched v u).reserve (i := .completion) (Q := consume v u x (turn s n))
    (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    (fun _ p => through_reader v u p hx) ?_
  rintro ⟨q,cons⟩
  exact no ⟨q,aligned ▸ cons.2.2⟩

theorem check_before (l : Fin 32) (hi : i ≤ (B (manager l)).last) :
    checkAt v u l i < (B (manager l)).ack i := by
  simp only [checkAt,hi,↓reduceIte,begin]
  rw [(v.schedule u l).2,Journal.controller_ack]
  unfold delay
  split <;> omega

include aligned in
/-- Each issuer is itself one of the readers, even on the two drain waits. -/
theorem need_return (hi : turn s n ≤ (B (manager l)).last+2)
    (wait : C.Waiting (S l) (checkAt v u l (turn s n))) :
    ∃ k < n, (ledger v u).Missing (.returns,s) k := by
  have row := credit_wait v u hi
  apply C.owed (projects v u) (d := size .returns) rfl
    ((account v u).object_at) wait row
  intro no
  refine ⟨.reader (manager l),(recipient _).mpr (manager_reads _),?_⟩
  rintro ⟨e,p⟩
  have ack : returnAt v u (manager l) (turn s n) e := p.2
  obtain ⟨q,pos,_⟩ := (credit_pays v u ack).after (check_before v u l ack.2.1) row
  exact no ⟨q,aligned ▸ pos⟩

end Lachesis.Gemm.CLC
