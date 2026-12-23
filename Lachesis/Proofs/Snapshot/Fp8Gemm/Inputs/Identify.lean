import Proofs.Snapshot.Fp8Gemm.Inputs.Reuse
import Proofs.Snapshot.Fp8Gemm.Inputs.Physical
import Proofs.Snapshot.Shared.Project.UnitWriter

/-! # From arbitrary control writes to the actual issuer, destination and turn -/
namespace Lachesis.Gemm.Inputs
open Front Project Flow Scheduler Reader Traffic Prologue Iterations

variable {ℓ : KLaunch} {a b c : Nat} {E : Type}
  {runs : Thread ℓ → List (StepOut Loc)}
  {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {u : Fin ℓ.nctas} {t : Thread ℓ}
  {y : Actor} {n j k : Nat}

  {h : Host ℓ program a b c} {v : View h runs G} {win : Nat → Nat → Fin 32}
  {p : Fin 2} {s : Fin 8} {m : Nat} {e f q : E} {d : Input}

variable {w : Key} {z : Seat}
local notation "R" => ℓ.clusters.rank (Fin.val (Prod.fst t))
local notation "X" => v.run t
local notation "S" => Trace.st X k

local notation "B" => ledger v u win
variable {out : StepOut Loc}

theorem asPair (h : Host ℓ program a b c) (even : R%2 = 0) :
    ∃ p, R = (lead p).val := by
  have := h.rank_lt t.1
  exact ⟨⟨R/2,by omega⟩,by simp only [lead]; omega⟩

theorem charge (w : Load.Worker v win t) (here : InCluster ℓ u t)
    (pos : (v.name e).record = some (t,k)) (hr : (runs t)[k]? = some out)
    (start : v.entry t ≤ k) (pc : (S).pc = 447 ∨ (S).pc = 503) :
    ∃ w, (B).Edit w e := by
  have live := v.index.record pos
  obtain ⟨n,bound,inside,z,im⟩ := w.visit start live.le (by unfold Load.marked; omega)
  obtain ⟨lo,hi⟩ := im.range inside live.le
  have atZ : (S).pc = z.armAt := by
    cases z <;> simp only [Load.Part.openAt,Load.Part.closeAt,Load.Part.armAt] at lo hi ⊢ <;> omega
  obtain ⟨_,pay,elect⟩ := im.credit inside.1 inside.2 live.le atZ
  obtain ⟨_,row⟩ := pay.arrive hr (h.barrier layout .here (by omega) (by omega)) (by decide) (by decide)
  rw [row] at hr
  simp only [Load.charge,Bool.and_eq_true,decide_eq_true_eq] at elect
  obtain ⟨p,who⟩ := asPair (t:=t) h elect.1
  refine ⟨(.full p,slot n),n/8,.arm,Paid.armAt (w:=w) ⟨here,who,elect.2⟩ ?_
    (v.index.singleton pos hr)⟩
  rw [unturn]
  exact ⟨bound,z,im,inside.1,inside.2,live.le,atZ⟩

theorem credit (w : Mma.Worker v win t) (here : InCluster ℓ u t)
    (wr : G.Writes e) (pos : (v.name e).record = some (t,k)) (hr : (runs t)[k]? = some out)
    (start : v.entry t ≤ k) (pc : (S).pc = 997) :
    ∃ w, (B).Edit w e := by
  obtain ⟨n,atK⟩ := w.visit start (v.index.record pos).le pc (by unfold Mma.marked; decide)
  obtain ⟨elect,_,tx⟩ := atK.commit
  obtain ⟨y,j,stamp⟩ := v.index.unitWriter wr pos hr (tx _ hr).kind
  obtain ⟨rfl,q,kth,lt,_⟩ := atK.signal stamp
  obtain ⟨p,who⟩ := asPair (t:=t) h w.lead
  rw [who] at kth
  refine ⟨(.empty ⟨q,lt⟩,slot n),n/8,.release p,Paid.done (w:=w) ⟨here,who,elect⟩ ?_ kth stamp⟩
  rwa [unturn]

end Lachesis.Gemm.Inputs
