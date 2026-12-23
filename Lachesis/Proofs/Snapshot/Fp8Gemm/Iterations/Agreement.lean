import Proofs.Snapshot.Fp8Gemm.Iterations.Recital
import Proofs.Snapshot.Fp8Gemm.Iterations.ElectionCode
import Proofs.Snapshot.Shared.Project.Agreed

/-! # All loader elections and inter-visit rendezvous agree -/
namespace Lachesis.Gemm.Iterations
open Front Project Flow Scheduler Reader

variable {ℓ : KLaunch} {a b c : Nat} {E : Type}
  {runs : Thread ℓ → List (StepOut Loc)}
  {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {u : Fin ℓ.nctas} {t : Thread ℓ}
  {y : Actor} {n i k : Nat}

open Prologue
namespace Load

variable {h : Host ℓ program a b c} (v : View h runs G)
local notation "X" => v.run t
local notation "L" => List.length (runs t)
local notation "A" => v.head t

variable {m p : Nat} {win : Nat → Nat → Fin 32}

private theorem member {site : Nat} (mem : site ∈ meetings ℓ) :
    site = 456 ∨ site = 512 ∨ site = 544 := by
  simp only [meetings,calls,List.mem_append,Trace.blocks,List.mem_flatten,
    List.mem_replicate,List.mem_singleton] at mem
  rcases mem with ((⟨w,⟨_,rfl⟩,h⟩|⟨w,⟨_,rfl⟩,h⟩)|h) <;> simp_all

theorem predicts (elec : Warp.Elections ℓ program runs (won win))
    (role : View.assigned t .loader) (seen : Present v t)
    (f : Frontier (X) p 372 m 2) :
    (X).Predicts m (Trace.repeats (meetings ℓ)) := by
  rcases le_or_gt L p with stopped|live
  · exact (Trace.Score.refl (X) p).repeated (k := 0) f stopped
      (fun i _ h _ _ => by omega)
  obtain ⟨b,endAt,score⟩ := perform v role seen f live
  apply score.repeated f endAt
  intro i _ lt clean mem
  rcases member mem with eq|eq|eq
  · simp only [eq]
    exact ⟨_,firstVote.pick,rfl,rfl,firstVote.ready (by rw [threads h]) elec (v.start t) eq lt.le clean⟩
  · simp only [eq]
    exact ⟨_,nextVote.pick,rfl,rfl,nextVote.ready (by rw [threads h]) elec (v.start t) eq lt.le clean⟩
  have line : program.body[((X).st i).pc]? = some (none,.barWarp (.imm full)) := by
    rw [eq]; exact bar
  exact ⟨_,line,rfl,rfl,Can.valid line rfl clean
    ⟨(fun _ => none,.num 0,.num 0),_,_,rfl⟩⟩

theorem agreement (elec : Warp.Elections ℓ program runs (won win))
    (role : View.assigned t .loader)
    (seen : ∀ y : Thread ℓ, y.1 = t.1 → y.2.val/32 = t.2.val/32 → Present v y)
    (live : i ≤ L) (later : 372 < ((X).st i).pc) :
    ((X).st i).fault = false ∧ (i < L → ((X).st (i+1)).fault = false) := by
  obtain ⟨_,_,n,base⟩ := Prologue.round v elec t
  apply base.after.cleared _ live later
  refine Trace.aligned («X» := v.run) (u := t.1.val) (w := t.2.val/32)
    («A» := Trace.repeats (meetings ℓ)) v.met ?_ rfl rfl le_rfl
  intro y hy wy
  obtain ⟨q,hq⟩ := base.allLeave y hy wy
  exact predicts v elec (role.mate hy wy) (seen y (Fin.ext hy) wy) hq

end Load

end Lachesis.Gemm.Iterations
