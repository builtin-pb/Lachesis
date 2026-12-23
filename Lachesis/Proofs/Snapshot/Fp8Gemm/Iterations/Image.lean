import Proofs.Snapshot.Fp8Gemm.Iterations.Pass
import Proofs.Snapshot.Fp8Gemm.Iterations.Agreement

/-! # An arbitrary, possibly interrupted, pass through either loader loop -/
namespace Lachesis.Gemm.Iterations
open Front Project Flow Scheduler Reader

variable {ℓ : KLaunch} {a b c : Nat} {E : Type}
  {runs : Thread ℓ → List (StepOut Loc)}
  {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {t : Thread ℓ} {r : Fin 4}
  {y : Actor} {n i j k : Nat}

open Prologue
namespace Load

variable {h : Host ℓ program a b c} (v : View h runs G)
local notation "X" => v.run t
local notation "R" => ℓ.clusters.rank (Fin.val (Prod.fst t))
local notation "Eₜ" => Prog.env (ℓ.prog program) t

variable {win : Nat → Nat → Fin 32} {p : Part}
local notation "W" => won win t
local notation "D" => charge R W

structure Worker (win : Nat → Nat → Fin 32) (t : Thread ℓ) : Prop where
  elec : Warp.Elections ℓ program runs (won win)
  role : View.assigned t .loader
  seen : ∀ y : Thread ℓ, y.1 = t.1 → y.2.val/32 = t.2.val/32 → Present v y

theorem fixed (h : Host ℓ program a b c) (n : Nat) (pay pick : Bool) :
    Slice.Fixed Eₜ limits (Part.args R t.2 n pay pick) := by
  have sa : (!pay).toNat ≤ 1 := by cases pay <;> decide
  unfold Part.args Part.values
  apply bounded h
  have := Nat.mod_lt R (show 0 < 2 by decide)
  intro d
  split <;> (try simp only [sent,Rotation.lap,Rotation.bit,ite_true]) <;> omega

def Image (win : Nat → Nat → Fin 32) (t : Thread ℓ) (p : Part) (n i j : Nat) : Prop :=
  let r := ℓ.clusters.rank t.1
  p.slice.Image (v.run t) i j (Part.args r t.2 n (charge r (won win t)) (won win t))

variable {v} (worker : Worker v win t)
include worker in
theorem project (entry : (X).reach i p.openAt [(340,some (sent n)),(p.cursor,some (n%8))])
    (walk : (X).Passage i j p.openAt p.closeAt) :
    Image v win t p n i j := by
  have ok : p.slice.check limits (Eₜ).code := p.checked
  refine Slice.Fragment.project (v.start t) (fixed h n D W) (config h) ok ?_ ?_ ?_
  · apply Slice.Fragment.beginAt (vs:=p.entry R n D) _ (p.init R t.2 n D W)
    rw [p.lo]
    intro live
    obtain ⟨pc,regs⟩ := entry live
    have lo : 405 < p.openAt := by cases p <;> decide
    have hi : p.openAt ≤ 643 := by cases p <;> decide
    exact ⟨pc,Traffic.follower h X (v.start t) live (by omega) (by omega),
      payer v worker.elec worker.role live (by omega) (by omega),regs⟩
  · rw [p.lo,p.hi]
    exact walk
  intro k _ _ lt post d term mem
  rw [p.external,List.mem_singleton,Prod.mk.injEq,Prod.mk.injEq] at mem
  obtain ⟨pc,rfl,rfl⟩ := mem
  obtain ⟨clean,_⟩ := agreement v worker.elec worker.role worker.seen lt.le (by rw [pc]; cases p <;> decide)
  cases p
  · exact firstVote.result (by rw [threads h]) worker.elec (v.start t) pc lt clean post
  exact nextVote.result (by rw [threads h]) worker.elec (v.start t) pc lt clean post

end Load

end Lachesis.Gemm.Iterations
