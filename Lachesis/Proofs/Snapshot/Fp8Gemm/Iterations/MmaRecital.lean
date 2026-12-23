import Proofs.Snapshot.Fp8Gemm.Iterations.Mma
import Proofs.Snapshot.Fp8Gemm.Iterations.Common

/-! # A word through every assigned multiply, ending before deallocation -/
namespace Lachesis.Gemm.Iterations
open Front Project Flow Scheduler Reader

variable {ℓ : KLaunch} {a b c : Nat} {E : Type}
  {runs : Thread ℓ → List (StepOut Loc)}
  {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {t : Thread ℓ} {l : Fin 32}
  {x : Actor} {n i : Nat}

open Prologue
namespace Mma

variable {h : Host ℓ program a b c} (v : View h runs G)
local notation "X" => v.run t
local notation "L" => List.length (runs t)
local notation "A" => v.head t
local notation "R" => ℓ.clusters.rank (Fin.val (Prod.fst t))

open Trace
variable {m p : Nat}

private theorem score (role : View.assigned t .mma) (seen : Present v t)
    (lead : R%2 = 0) (le : v.entry t ≤ L) (hi : i ≤ (v.book t).last) :
    (X).Score (A i) (A (i+1)) (ballotsAt ℓ) := by
  obtain ⟨z,_,path,_,_,b⟩ := visits v (current v role seen lead hi)
  obtain ⟨q,eq,atQ,l,prior⟩ := v.boundary t role hi le
  rw [eq]
  have both := b.complete path l atQ prior final
    (v:=[]) (by
      change Score.scan 1024 1024 [] program.body
      rfl) continueAt
  rwa [List.append_nil] at both

theorem perform (role : View.assigned t .mma) (seen : Present v t) (lead : R%2 = 0)
    (aligned : AlignedTurns v t n) (f : Frontier (X) p 372 m 2) :
    ∃ b, A (n+1) ≤ b ∧ (X).Score p b (meetings ℓ (n+1)) := by
  rcases le_or_gt L p with stopped|live
  · exact ⟨max (A (n+1)) (p+1),le_max_left ..,by
      refine ⟨(Nat.le_succ _).trans (le_max_right ..),?_,?_⟩
      · have := le_max_right (A (n+1)) (p+1)
        intro bound
        omega
      intro i lo _ lt
      omega⟩
  obtain ⟨q,g⟩ := (v.log t).chose
  obtain rfl := g.arrives f live
  unfold View.assigned at role
  rw [role] at g
  have index : v.entry t = p+7 := g.index
  have dispatch : (X).Score p (v.entry t) [] := by
    rw [index]
    exact Score.unmasked selection (fun l => (f.active l).1)
  refine ⟨A (n+1),le_rfl,?_⟩
  rcases le_or_gt (v.entry t) L with le|late
  · obtain ⟨_,s,_⟩ := v.turns t (d := .mma) role le
    have pre := Score.of_passage s.setup (fun _ => s.entry) startUp
    have turns := Score.repeatVisits (x:=X) (w:=ballotsAt ℓ) (n:=n+1) (atStep:=A) (by
      intro i hi
      by_cases h : i ≤ (v.book t).last
      · exact score v role seen lead le h
      exact Score.absent ((v.grows t).monotone (Nat.le_succ _))
        (aligned.short (Nat.le_of_lt_succ hi) (by omega)) _)
    exact dispatch.join (pre.join turns)
  exact dispatch.join (Score.absent (v.lower t _) late _)

end Mma

end Lachesis.Gemm.Iterations
