import Proofs.Snapshot.Fp8Gemm.Accum.Settled
import Proofs.Snapshot.Fp8Gemm.Defined.Undefined
import Proofs.Snapshot.Fp8Gemm.Output.Memory
import Proofs.Snapshot.Fp8Gemm.Shared.Inputs
import Proofs.Snapshot.Fp8Gemm.Shared.Objects
import Proofs.Snapshot.Fp8Gemm.Shared.Stranger

/-! # The obligations of every launch

Each location of an execution is settled by the region it lies in, each barrier update is within its phase window, and
each allocator ends empty. -/
namespace Lachesis.Gemm
open Front Project Flow Traffic

variable {ℓ : KLaunch} {a b c : Nat} (h : Host ℓ program a b c) {runs : Thread ℓ → List (StepOut Loc)}
  (hr : (ℓ.prog program).Runs runs) {E : Type} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  (hx : (ℓ.prog program).Executes runs G) (ad : G.Admitted)
include h hr hx ad

/-- A complete view of runs without failures, with what its waits have seen, ending where the runs do. -/
theorem full_at {S : Thread ℓ → State} (run : ∀ t, Run ((ℓ.prog program).env t) ((ℓ.prog program).env t).start (runs t) (S t)) :
    ∃ (v : View h runs G) (win : Nat → Nat → Fin 32), Cells.Full v win ∧ ∀ t, (v.run t).st (runs t).length = S t := by
  obtain ⟨name,index,all⟩ := Index.full hx
  choose tape last using fun t => Flow.of_run (run t)
  obtain ⟨v,names,states⟩ := View.actual h index all.units ad hr tape
  have total : Total (ℓ.prog program) runs v.name := by rw [names]; exact all
  have real (t) : (v.run t).Sound := fun i r row => by rw [states]; exact (tape t).step row
  obtain ⟨win,elec⟩ := Warp.issued_winners v.issued v.met
  have geo := Exist.Cluster.frame (ℓ := ℓ) decoded h.admits.tiles h.admits.even h.elements
  have team (u) : Iterations.Workers v u win :=
    ⟨fun _ _ role => ⟨elec,role,fun t _ _ => Iterations.covered v total t⟩,
      fun _ _ role lead => Iterations.Mma.worker v geo hr.2.2 total elec role lead⟩
  exact ⟨v,win,⟨real,total,Accum.rings hr.2.2 total team,Defined.handle v hx total hr.2.2,
    fun t => Iterations.covered v total t,elec,hr.2.2⟩,fun t => by rw [states]; exact last t⟩

theorem full : ∃ (v : View h runs G) (win : Nat → Nat → Fin 32), Cells.Full v win := by
  choose S run using hr.1
  obtain ⟨v,win,F,_⟩ := full_at h hr hx ad run
  exact ⟨v,win,F⟩

theorem settled (l : Loc) : Settled G l := by
  have ⟨_,_,_,_,_,_,_,space,_⟩ := id hx
  have outer (no : G.space l ≠ .shared ∧ G.space l ≠ .tmem ∧ G.space l ≠ .res) := Output.settled_outer h hr hx ad l no
  cases l with
  | heap => exact outer (by rw [space]; exact ⟨nofun,nofun,nofun⟩)
  | cell u row col =>
    obtain ⟨v,win,F⟩ := full h hr hx ad
    exact Cells.settled F u row col
  | hand u => exact Shared.settled_words h hr hx ad _ (.inr ⟨u,rfl⟩)
  | byte name home off =>
    match home with
    | none =>
      refine outer ?_
      rw [space]
      change program.V.spaceOf (.byte name none off) ≠ .shared ∧ program.V.spaceOf (.byte name none off) ≠ .tmem ∧ program.V.spaceOf (.byte name none off) ≠ .res
      unfold Vars.spaceOf
      split <;> exact ⟨nofun,nofun,nofun⟩
    | some (u,some t) => exact outer (by rw [space]; exact ⟨nofun,nofun,nofun⟩)
    | some (u,none) =>
      by_cases one : name = "_ZN7cutlass4smemE"
      · subst one
        change Settled G (octet u off)
        rcases Nat.lt_or_ge off 344 with a|a
        · exact (Accum.controlled_bytes h hr hx ad u off a).settled
        rcases Nat.lt_or_ge off 352 with b|b
        · exact Accum.settled_gap h hr hx ad u off a b
        rcases Nat.lt_or_ge off 512 with c|c
        · exact Shared.settled_replies h hr hx ad u off b c
        rcases Nat.lt_or_ge off 33792 with d|d
        · exact Output.settled_staging h hr hx ad u off c d
        exact Shared.settled_inputs h hr hx ad u off d
      obtain ⟨v,_⟩ := full h hr hx ad
      exact Shared.strange v one
  | _ => exact Shared.settled_words h hr hx ad _ (.inl (by rw [space]; rfl))

end Lachesis.Gemm
