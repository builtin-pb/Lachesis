import Proofs.Snapshot.Fp8Gemm.CLC.Value

/-! # What the manager has already observed before another request -/
namespace Lachesis.Gemm.CLC
open Front Project Flow Scheduler Reader

variable {ℓ : KLaunch} {a b c : Nat} {E : Type}
  {runs : Thread ℓ → List (StepOut Loc)}
  {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {u : Fin ℓ.nctas} {t : Thread ℓ} {r : Fin 4} {l : Fin 32}
  {x : Actor} {i j k : Nat}
variable {h : Host ℓ program a b c} (v : View h runs G) (u : Fin ℓ.nctas)
  {e f q : E}
local notation "T" => place h u
local notation "B" => fun x => v.book (place h u x)
local notation "S" => fun l => place h u (manager l)

theorem prior_ack (hx : x ∈ readers) (hi : i ≤ (B x).last)
    (held : Project.Held G (T x) j e) (live : j < (runs (T x)).length)
    (earlier : (B x).ack i < j) : ∃ q, returnAt v u x i q := by
  have row := List.getElem?_eq_getElem (earlier.trans live)
  obtain ⟨b,out⟩ := credit_row v u hx hi row
  rw [out] at row
  obtain ⟨a,pos,_⟩ := v.index.prior held earlier row (k := 0)
    (v := receipt (bytes (ℓ.clusters.cta u 0) (Scheduler.word 224 i) 8) 0 b) rfl
  exact ⟨a,hx,hi,pos⟩

theorem ack_load (p : returnAt v u x i e) : ∃ q, reading v u x i q := by
  rw [← turn_index i] at p ⊢
  obtain ⟨_,a,_,_,_,_,read,_⟩ := released v u p
  exact ⟨a,read⟩

theorem ack_earlier (l : Fin 32) (lt : i < j) :
    (B (manager l)).ack i < begin v u l j := by
  have shape := (v.schedule u l).2
  have step := (pos_inc (v.entry (T (manager l))) l).monotone (show i+1 ≤ j from lt)
  rw [pos_succ] at step
  dsimp only
  rw [shape,Journal.controller_ack]
  unfold begin
  dsimp only
  unfold delay
  unfold span at step
  split <;> split at step <;> omega

theorem ack_before (p : deposits v u r j e) (lt : i < j) :
    ∃ q, returnAt v u (manager 0) i q := by
  have live := v.index.record (e := e) (t := S 0) (i := begin v u 0 j+26)
    (by rw [p.2]; rfl)
  exact prior_ack v u (manager_reads 0) (lt.le.trans p.1) (v.index.heldUnit (v.run _) p.2) live
    ((ack_earlier v u 0 lt).trans_le (Nat.le_add_right _ _))

theorem earlier_success (sch : (ℓ.prog program).Scheduled runs)
    (p : deposits v u r j e) (lt : i < j) :
    ∃ a, reading v u (manager 0) i a ∧ offered v u i ((B (manager 0)).raw i) ∧
      ((B (manager 0)).raw i).testBit 64 := by
  obtain ⟨_,post⟩ := ack_before v u p lt
  obtain ⟨a,read⟩ := ack_load v u post
  exact ⟨a,read,seen v u sch read,(v.lane u (manager_reads 0)).ok i (lt.trans_le p.1)⟩

end Lachesis.Gemm.CLC
