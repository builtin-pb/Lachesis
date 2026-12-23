import Proofs.Snapshot.Fp8Gemm.Permit.Classify
import Proofs.Snapshot.Fp8Gemm.Account

/-! # The loader and scheduler match exactly on both words -/
namespace Lachesis.Gemm.Permit
open Front Project Flow Scheduler Reader

variable {ℓ : KLaunch} {a b c : Nat} {E : Type}
  {runs : Thread ℓ → List (StepOut Loc)}
  {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {u : Fin ℓ.nctas} {t : Thread ℓ} {r : Fin 4} {l : Fin 32}
  {x : Actor} {n j k : Nat}
open CLC (turn cell slot_turn turn_index turn_inj advance)
variable {h : Host ℓ program a b c} (v : View h runs G) (u : Fin ℓ.nctas)
  {e q : E} {m : Nat} {s : Fin 2} {d : Side} {w : Key}
local notation "T" => place h u

open Prologue

theorem bounds (w : Key) : 304 ≤ address w ∧ address w ≤ 328 ∧ address w % 8 = 0 := by
  unfold address
  cases w.1 <;> simp only [baseAt] <;> omega

def ring : Ring v u (ledger v u) where
  rank _ := 0
  offset := address
  aligned w := ⟨by have := bounds w; omega,(bounds w).2.2⟩
  count w := by
    rcases w with ⟨d,s⟩
    have slots : s = 0 ∨ s = 1 := by omega
    cases d <;> rcases slots with rfl|rfl <;> rfl
  apart {w w'} _ addr := by
    rcases w with ⟨d,s⟩
    rcases w' with ⟨d',s'⟩
    cases d <;> cases d' <;> simp [address,baseAt,Fin.ext_iff] at addr ⊢ <;> omega
  source {w e x k out j} wr pos row hit point lt late := by
    have range := bounds w
    have sep : ¬Traffic.schedulerByte (address w+j) := by unfold Traffic.schedulerByte; omega
    have source := (Traffic.writers h (v.run _) (v.start _) hit row).control hit (by omega) sep
    exact actor v u wr point sep pos row hit (by omega)
  pay p := ⟨_,_,pays v u p.2⟩
  ask q := ask v u q

def account : Account v (ledger v u) := (ring v u).account

theorem projects : (ledger v u).Projects G :=
  (account v u).projects (guard v u) (balanced v u) (label v u)

theorem matched : (ledger v u).Matched G := (projects v u).matched v.admitted

end Lachesis.Gemm.Permit
