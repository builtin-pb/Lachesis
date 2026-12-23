import Proofs.Snapshot.Fp8Gemm.Halt.Retire

/-! # All scheduling lanes finish after the readers retire -/
namespace Lachesis.Gemm.Halt
open Front Project Flow Scheduler Reader CLC

variable {ℓ : KLaunch} {a b c : Nat} {h : Host ℓ program a b c}
  {x : Actor} {n i j : Nat} {l : Fin 32}
  {C : Stall (ℓ.prog program)}

variable {v : View h C.runs C.H} {u : Fin ℓ.nctas} (f : Halt v u)
local notation "B" => fun x => v.book (place h u x)
local notation "S" => fun l => place h u (manager l)

theorem finish (all : ∀ j ≤ f.stream.extra, f.retired j) (l : Fin 32) :
    ¬C.Waiting (S l) (f.stop (manager l)) := by
  intro p
  let n := (B (manager l)).last
  obtain ⟨final,past⟩ := all _ le_rfl _ (manager_reads l)
  have eq : f.stream.extra = n := (f.agreed (manager_reads l) final past).2.mpr rfl
  have lo := f.next final past
  rw [eq] at lo
  let b := begin v u l (n+1)
  have exit := (v.schedule u l).1.exit
  have len := C.record p
  have cap : (C.runs (S l)).length ≤ b+16+1 := exit.limit
  by_cases lt : f.stop (manager l) < b + 16
  · obtain ⟨_,stop⟩ := (f.cursor (manager l)).position (f.actual _) (v.schedule u l).1.last lo lt
    change f.stop (manager l) ∈ [b+5,b+14] at stop
    have grant (i) (hi : i ≤ n+2) : ¬ C.Waiting (S l) (checkAt v u l i) :=
      f.no_return_wait hi (fun j h => all j (by omega))
    rcases List.mem_cons.mp stop with a|a
    · have same : checkAt v u l (n+1) = b + 5 := by
        change (if n+1 ≤ n then _ else b+(if n+1 = n+1 then 5 else 14)) = _
        simp
      rw [a,← same] at p
      exact grant _ (by omega) p
    have same : checkAt v u l (n+2) = b + 14 := by
      change (if n+2 ≤ n then _ else b+(if n+2 = n+1 then 5 else 14)) = _
      simp
    rw [List.mem_singleton.mp a,← same] at p
    exact grant _ le_rfl p
  have e : f.stop (manager l) = b+16 := by omega
  rw [e] at p len
  have bad := C.blocks p (exit.last len).1
  simp [Blocks] at bad

end Lachesis.Gemm.Halt
