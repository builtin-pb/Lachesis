import Proofs.Snapshot.Fp8Gemm.Iterations.MmaAgreement
import Proofs.Snapshot.Fp8Gemm.Iterations.Image

/-! # Cluster-local coverage in both judgments -/
namespace Lachesis.Gemm.Iterations
open Front Project Flow Scheduler Reader

variable {ℓ : KLaunch} {a b c : Nat} {E : Type}
  {runs : Thread ℓ → List (StepOut Loc)}
  {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {u : Fin ℓ.nctas} {t : Thread ℓ}
  {x y : Actor} {k : Nat}

open Prologue

variable {h : Host ℓ program a b c} {v : View h runs G} {win : Nat → Nat → Fin 32}

structure Workers (v : View h runs G) (u : Fin ℓ.nctas) (win : Nat → Nat → Fin 32) : Prop where
  load : ∀ t, InCluster ℓ u t → View.assigned t .loader → Load.Worker v win t
  multiply : ∀ t : Thread ℓ, InCluster ℓ u t → View.assigned t .mma →
    ℓ.clusters.rank t.1 % 2 = 0 → Mma.Worker v win t

namespace Workers

theorem issued (v : View h runs G) (geo : Exist.Cluster.Frame ℓ program)
    (sch : (ℓ.prog program).Scheduled runs)
    (total : Total (ℓ.prog program) runs v.name) :
    ∃ win, ∀ u, Workers v u win := by
  obtain ⟨win,elec⟩ := Warp.issued_winners v.issued v.met
  refine ⟨win,fun _ => ⟨?_,?_⟩⟩
  · exact fun _ _ role => ⟨elec,role,fun t _ _ => covered v total t⟩
  exact fun _ _ role lead => Mma.worker v geo sch total elec role lead

theorem stopped {C : Stall (ℓ.prog program)} {v : View h C.runs C.H} (f : Halt v u) :
    ∃ win, Workers v u win := by
  obtain ⟨win,elec⟩ := Warp.issued_winners v.issued v.met
  have seen {t} (inC : InCluster ℓ u t) : Present v t := by
    obtain ⟨x,rfl⟩ := place_covers h inC
    exact prior f x
  refine ⟨win,?_,?_⟩
  · intro t inC role
    exact ⟨elec,role,fun y eq _ => seen (by unfold InCluster; rw [eq]; exact inC)⟩
  intro t inC role lead
  refine ⟨elec,role,seen inC,lead,?_⟩
  intro k lt _
  rw [f.actual]
  exact (C.tape t).fault_free lt

end Workers

end Lachesis.Gemm.Iterations
