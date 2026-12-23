import Proofs.Snapshot.Shared.Project.Initial
import Proofs.Snapshot.Fp8Gemm.Scheduler.Select

/-! # Scheduling is selected by launch coordinates alone

For undefined behavior, the witness can contain later effects after a
failure. Admission of the issued execution supplies the source of a
shuffle. For hangs, the execution need not be admitted and a valid
continuation suffices. Neither proof assumes a warp trace certificate.
-/

namespace Lachesis.Gemm.Scheduler
open Front Project Flow

set_option maxRecDepth 64000
set_option maxHeartbeats 30000000 in
theorem before_shuffle : plain program.body 5 := by by_reduction
set_option maxHeartbeats 30000000 in
theorem once : Interval.check ⟨0,5,[]⟩ program.body := by by_reduction

variable {ℓ : KLaunch} {a b c : Nat}
  {runs : Fin ℓ.nctas × Fin ℓ.nthreads → List (StepOut Loc)}
  {t : Fin ℓ.nctas × Fin ℓ.nthreads}
  (h : Host ℓ program a b c)

include h

private theorem value (u : Fin ℓ.nctas × Fin ℓ.nthreads)
    (x : Trace ((ℓ.prog program).env u) (runs u)) (start : x.st 0 = ((ℓ.prog program).env u).start)
    (lt : 5 < (runs u).length) :
    (x.st 5).val ((ℓ.prog program).env u) (.reg 15) = some (u.2.val / 32) ∧ u.2.val / 32 < 2^32 := by
  have ht := Nat.lt_of_lt_of_eq u.2.isLt (threads h)
  exact ⟨warp_number h (u := u.1) (t := u.2) x start lt.le (x.head start rfl before_shuffle lt le_rfl).1,
    by omega⟩

variable (issued : ∀ t, Prog.Later ((ℓ.prog program).env t) ((ℓ.prog program).env t).start (runs t))
  (met : (ℓ.prog program).Met runs)
  (x : Trace ((ℓ.prog program).env t) (runs t)) (start : x.st 0 = ((ℓ.prog program).env t).start)

include issued met start

private theorem initialized
    (supply : ∀ ins v, ownAt runs t 5 0 0 = some (.meet (.meet t.1 (t.2/32) 0) ⟨5,t.2/32⟩ ins) →
      ownAt runs t 5 1 0 = some (.acc ⟨[.meet t.1 (t.2/32) 0],
        .read .weak (.wait (.reached ((ℓ.prog program).env t).peers)) v⟩) →
      ins 0 = none → (x.st 6).fault = true → (runs t).length ≤ 6) :
    Broadcast (u := t.1) (t := t.2) x := by
  intro i lt at5 next
  have le : 5 ≤ i := by
    by_contra! short
    have := (x.head start rfl before_shuffle lt short.le).1
    omega
  obtain ⟨ins,ev,⟨v,wait⟩,result⟩ :=
    initial_shuffle (val := fun _ w => w) before_shuffle broadcast (by decide)
      (value h) issued met x start (show 5 < (runs t).length by omega)
  rcases result with ⟨absent,hf,stopped⟩ | ⟨_,pc,reg⟩
  · have := supply ins v ev wait absent hf
    obtain rfl : i = 5 := by omega
    omega
  by_cases later : 6 ≤ i
  · have := x.past_head once (Nat.lt_of_lt_of_eq (Nat.lt_succ_self 5) pc.symm) later lt.le
    omega
  obtain rfl : i = 5 := by omega
  exact reg

variable {E : Type} {G : Exec (ids (Fin ℓ.nctas × Fin ℓ.nthreads) Nat Nat Loc) E}

theorem issued_broadcast (events : (ℓ.prog program).Executes runs G) (adm : G.Admitted) :
    Broadcast (u := t.1) (t := t.2) x := by
  apply initialized h issued met x start
  intro ins v present wait missing _
  have whole : ℓ.nthreads % 32 = 0 := by rw [threads h]
  rw [Warp.peers whole] at wait
  obtain ⟨_,hb⟩ := events.own_event wait
  have := Warp.instance_full whole issued met events.upTo (Warp.covered events) adm present hb 0
  simp [missing] at this

omit issued met start in
theorem run_broadcast (hr : (ℓ.prog program).Runs runs)
    (tape : Tape ((ℓ.prog program).env t) (runs t)) :
    Broadcast (u := t.1) (t := t.2)
      ⟨tape.st,fun _ _ h => .inl (tape.step h)⟩ := by
  let y : Trace ((ℓ.prog program).env t) (runs t) := ⟨tape.st,fun _ _ h => .inl (tape.step h)⟩
  apply initialized h hr.later hr.2.1 y tape.start
  intro _ _ _ _ _ hf
  by_contra! later
  exact Bool.false_ne_true ((tape.fault_free later).symm.trans hf)

end Lachesis.Gemm.Scheduler
