import Proofs.Snapshot.Fp8Gemm.Prologue.Assign
import Proofs.Snapshot.Fp8Gemm.Traffic.Rings
import Proofs.Snapshot.Shared.Project.Singleton

/-! # Reverse every early write to a word -/
namespace Lachesis.Gemm
open Front Project

def early {ℓ : KLaunch} {a b c : Nat} {E : Type}
    {runs : Thread ℓ → List (StepOut Loc)}
    {G : Exec (ids (Thread ℓ) Nat Nat Loc) E} {h : Host ℓ program a b c}
    (v : View h runs G) (e : E) : Prop :=
  ∃ t k, (v.name e).record = some (t,k) ∧ ((v.run t).st k).pc < 372

namespace Prologue
open Front Project Flow Scheduler Reader

variable {ℓ : KLaunch} {a b c : Nat} {E : Type}
  {runs : Thread ℓ → List (StepOut Loc)}
  {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {u : Fin ℓ.nctas} {t : Thread ℓ}
  {n i j k : Nat}

  {h : Host ℓ program a b c} {v : View h runs G}
  {e : E} {m p q r₀ w off : Nat}
  {win : Nat → Nat → Fin 32}

open Traffic

private theorem first {out : StepOut Loc} {src lane dst p : Nat} (al : Aligned off)
    (writer : Writer ℓ src lane dst j p out) (lt : p < 372)
    (lo : off ≤ j) (hi : j < off+8) :
    dst = src ∧ p = startPC off ∧
      ∃ bytes n, out = ⟨[[.acc ⟨bytes,.fresh n⟩]],[]⟩ := by
  obtain ⟨lim,even⟩ := al
  cases writer with
  | store h => have := h.bounds; omega
  | alloc | reply | arm => omega
  | tile _ _ _ _ _ from_ => have := (Traffic.Input.low _ _).trans from_; omega
  | signal pc => unfold inboundPC at pc; omega
  | ack h => simp [Traffic.credit] at h; omega
  | arrive _ _ atAddress | commit _ _ _ atAddress => omega
  | @init start n _ even' origin _ span eq =>
    have a := Traffic.within span
    have : start = off := by omega
    subst start
    exact ⟨a.1,origin,_,_,eq⟩

theorem origin {p : Loc} (v : View h runs G) (u : Fin ℓ.nctas) (al : Aligned off)
    (wr : G.Writes e) (onWord : p ∈ bytes u off 8) (point : G.In e p) (before : early v e) :
    G.IsMbarInit e ∧ ∃ t i, v.name e = .own t i 0 0 ∧ t.1 = u ∧
      i < (runs t).length ∧ ((v.run t).st i).pc = startPC off := by
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp onWord
  have := List.mem_range.mp hj
  obtain ⟨t,i,atI,low⟩ := before
  obtain ⟨_,_,row,pos,rec,hit⟩ := source_event h v.run v.start v.index.atName wr point
    (v.index.live atI)
  cases Option.some.inj (atI.symm.trans pos)
  obtain ⟨cta,site,ls,n,rfl⟩ := first al hit low (by omega) (by omega)
  have addr := v.index.singleton atI rec
  have hx := v.index.own addr rec (v := .acc ⟨ls,.fresh n⟩) rfl
  exact ⟨⟨_,_,_,_,_,hx⟩,_,_,addr,Fin.ext cta.symm,v.index.record atI,site⟩

end Prologue
end Lachesis.Gemm
