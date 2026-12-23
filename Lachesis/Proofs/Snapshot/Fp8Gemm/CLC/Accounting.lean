import Proofs.Snapshot.Fp8Gemm.CLC.Guard
import Proofs.Snapshot.Fp8Gemm.CLC.Physical

/-! # Discharge counting from the initialization sequence -/
namespace Lachesis.Gemm.CLC
open Front Project Flow Scheduler Reader

variable {ℓ : KLaunch} {a b c : Nat} {E : Type}
  {runs : Thread ℓ → List (StepOut Loc)}
  {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {u : Fin ℓ.nctas} {t : Thread ℓ} {r : Fin 4}
  {x : Actor} {n i : Nat}
variable {h : Host ℓ program a b c} (v : View h runs G) (u : Fin ℓ.nctas)
  {e f q : E} {s : Fin 2} {w : Key} {z : Member}

open Prologue

def address (w : Key) := offset w.1 + 8*w.2.val

theorem aligned (w : Key) : 208 ≤ address w ∧ address w ≤ 232 ∧ address w%8 = 0 := by
  unfold address
  cases w.1 <;> simp only [offset] <;> omega

def ring : Ring v u (ledger v u) where
  rank w := atRank w.1
  offset := address
  aligned w := ⟨by have := aligned w; omega,(aligned w).2.2⟩
  count w := by
    refine congrArg Protocol.Counter.mbar ?_
    rcases w with ⟨ch,s⟩
    have slots : s = 0 ∨ s = 1 := by omega
    cases ch <;> rcases slots with rfl|rfl <;> rfl
  apart {w w'} rank addr := by
    rcases w with ⟨c,s⟩
    rcases w' with ⟨c',s'⟩
    cases c <;> cases c' <;> simp only [atRank,address,offset] at rank addr <;>
      first | omega | (obtain rfl : s = s' := Fin.ext (by omega); first | rfl | rw [rank])
  source {w e x k out j} wr pos row hit point lt late := by
    have := aligned w
    have mem : Traffic.schedulerByte (address w+j) := .inl (by omega)
    rcases (v.log _).posts h row hit mem (Traffic.writers h (v.run _) (v.start _) hit row) with ⟨off,lo,hi,al,pc⟩|actor
    · rw [pc] at late
      have : off = 208 ∨ off = 216 ∨ off = 224 ∨ off = 232 := by omega
      rcases this with rfl|rfl|rfl|rfl <;> exact absurd late (by decide)
    rw [place_job,place_lane] at actor
    refine (location_write v u wr pos actor).resolve_right fun ⟨r,i,put⟩ => ?_
    obtain ⟨_,_,_,_,he⟩ := data_event v u put
    rw [Exec.In,Exec.fp,he] at point
    have lower := (Traffic.within point).2.1
    unfold Scheduler.payload at lower
    omega
  pay p := pays v u p
  ask q := ask v u q

def account : Account v (ledger v u) := (ring v u).account

theorem projects : (ledger v u).Projects G :=
  (account v u).projects (guard v u) (fun w n => balanced w.1 n) (label v u)

theorem matched : (ledger v u).Matched G := (projects v u).matched v.admitted

end Lachesis.Gemm.CLC
