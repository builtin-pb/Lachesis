import Proofs.Snapshot.Fp8Gemm.CLC.Ledger
import Proofs.Snapshot.Fp8Gemm.Scheduler.Request
import Proofs.Snapshot.Fp8Gemm.Traffic.Writer

/-! # Records at the payment positions -/
namespace Lachesis.Gemm.CLC
open Front Project Flow Scheduler Reader

variable {ℓ : KLaunch} {a b c : Nat} {E : Type}
  {runs : Thread ℓ → List (StepOut Loc)}
  {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {u : Fin ℓ.nctas} {t : Thread ℓ} {r : Fin 4} {l : Fin 32}
  {x y : Actor} {i : Nat}
variable {h : Host ℓ program a b c} (v : View h runs G) (u : Fin ℓ.nctas)
  {e f : E} {z : Member}
local notation "T" => place h u
local notation "B" => fun x => v.book (place h u x)
local notation "S" => fun l => place h u (manager l)

variable {out : StepOut Loc}

def armer (r : Fin 4) : Fin 32 := ⟨r.val,by omega⟩

theorem credit_row (hx : x ∈ readers) (le : i ≤ (B x).last)
    (atP : (runs (T x))[(B x).ack i]? = some out) :
    ∃ value, out = Traffic.post (ℓ.clusters.cta u 0) (Scheduler.word 224 i) 0 value := by
  have row := (v.lane u hx).post i le
  have bar := h.barrier (u := (T x).1) (t := (T x).2) (off := Scheduler.word 224 i)
    layout (.there 0 (by decide)) (by unfold Scheduler.word slot; omega) (by unfold Scheduler.word; omega)
  rw [place_home h u x (by decide : 0 < 4)] at bar
  exact row.arrive atP bar (by decide) (by decide)

theorem arm_row (le : i ≤ (B (manager (armer r))).last)
    (atP : (runs (S (armer r)))[begin v u (armer r) i+21]? = some out) :
    ∃ value, out = Traffic.post (ℓ.clusters.cta u r) (Scheduler.word 208 i) 16 value := by
  have row := ((v.schedule u (armer r)).1.sends le).arm r.isLt
  have bar := h.barrier (u := (S (armer r)).1) (t := (S (armer r)).2) (off := Scheduler.word 208 i)
    layout (.there r r.isLt) (by unfold Scheduler.word slot; omega) (by unfold Scheduler.word; omega)
  rw [place_home h u _ r.isLt] at bar
  exact row.arrive atP bar (by decide) (by decide)

theorem reply_row (le : i ≤ (B (manager 0)).last)
    (atP : (runs (S 0))[begin v u 0 i+26]? = some out) :
    ∃ raw a b c d, out = sent ℓ (S 0).1 (payload i) (Scheduler.word 208 i) raw a b c d := by
  have row := ((v.schedule u 0).1.sends le).issue rfl
  have root : ℓ.clusters.rank (S 0).1 = 0 := place_rank h u (manager 0)
  have send := h.cancel (t := (S 0).2) (off := payload i) (mb := Scheduler.word 208 i)
    layout root (by unfold payload slot; omega) (by unfold payload; omega)
    (by unfold Scheduler.word slot; omega) (by unfold Scheduler.word; omega)
  exact send.2 _ _ (row atP).1

theorem delivered_at {raw d y z : Nat} {a b c e : Val} (r : Fin 4) :
    let out := sent ℓ d y z raw a b c e
    (out.own[0]?).bind (·[r.val]?) = some (.issue (.tryCancel raw)) ∧
    ∃ f, out.unit[r.val]? = some (copy (ℓ.clusters.cta d r) y z raw f) := by
  obtain ⟨r,hr⟩ := r
  interval_cases r <;> exact ⟨rfl,_,rfl⟩

end Lachesis.Gemm.CLC
