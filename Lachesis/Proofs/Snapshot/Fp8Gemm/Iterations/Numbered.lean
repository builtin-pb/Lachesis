import Proofs.Snapshot.Fp8Gemm.Iterations.Image
import Proofs.Snapshot.Fp8Gemm.Iterations.Stack

/-! # Identify every actual visit of either loop by a single ordinal -/
namespace Lachesis.Gemm.Iterations
open Front Project Flow Scheduler Reader

variable {ℓ : KLaunch} {a b c : Nat} {E : Type}
  {runs : Thread ℓ → List (StepOut Loc)}
  {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {t : Thread ℓ} {r : Fin 4} {l : Fin 32}
  {x y : Actor} {k : Nat}

open Prologue
namespace Load

variable {h : Host ℓ program a b c} {v : View h runs G}
local notation "X" => v.run t

variable {win : Nat → Nat → Fin 32} {p : Part}

def marked (pc : Nat) : Prop := 439 ≤ pc ∧ pc ≤ 489 ∨ 495 ≤ pc ∧ pc ≤ 542

def pass (v : View h runs G) (win : Nat → Nat → Fin 32) (t : Thread ℓ)
    (m : Nat) (s : Segment) : Prop := ∃ p, Image v win t p m s.first s.last

theorem Worker.numbered (worker : Worker v win t) :
    ∃ f, Track v t (fun k => marked ((X).st k).pc) (pass v win t) f := by
  apply stack v worker.role last (fun _ h => by unfold marked at h; omega)
  intro m bound
  obtain ⟨z,p,q,path,_,fst,snd,between,_⟩ :=
    passes v (current v worker.role (worker.seen t rfl rfl) bound)
  have l := fst.number (spec:=pass v win t) (m*count ℓ) (by
    intro r _ entry walk
    refine ⟨.first,project worker ?_ walk⟩
    intro live
    obtain ⟨pc,g⟩ := entry live
    exact ⟨pc,g.2.2.2.2.2.2.1,g.2.2.2.2.2.2.2.2.2.2.1,trivial⟩)
  have r := snd.number (spec:=pass v win t) (m*count ℓ + limit ℓ) (by
    intro r _ entry walk
    refine ⟨.rest,project worker ?_ walk⟩
    intro live
    obtain ⟨pc,g⟩ := entry live
    exact ⟨pc,g.2.2.2.2.2.2.1,g.2.2.2.2.2.2.2.2.2.2.1,trivial⟩)
  have both := l.merge r (hit:=fun k => marked ((X).st k).pc) (by omega) (by omega) (by
    intro a b x y lo hi _
    have le := between (a - m*count ℓ) (by omega) (b - (m*count ℓ + limit ℓ)) (by omega)
    have pos := fst.grows (Nat.lt_succ_self (a - m*count ℓ))
    exact (Nat.sub_lt (Nat.zero_le _ |>.trans_lt pos) Nat.zero_lt_one).trans_le le)
    (fun _ _ _ _ on => on)
  rw [Nat.add_assoc _ (limit ℓ) (extra ℓ),(bounds h).2.2.1] at both
  exact ⟨z,both.choose,path,both.choose_spec⟩

end Load

end Lachesis.Gemm.Iterations
