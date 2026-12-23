import Proofs.Snapshot.Shared.Project.Meeting

/-! # Advancing to the same next meeting through an election -/

namespace Lachesis.Project
open Warp Flow Front

variable {ℓ : KLaunch} {d : KDecoded}
  {runs : Fin ℓ.nctas × Fin ℓ.nthreads → List (StepOut Loc)}
  {x : ∀ t, Trace ((ℓ.prog d).env t) (runs t)}
  {t : Fin ℓ.nctas × Fin ℓ.nthreads}
  {p n m c u w i j : Nat}

private theorem present (hw : ℓ.nthreads % 32 = 0) (hn : n < 32) :
    ((ℓ.prog d).env t).lanes.testBit n := by
  change (ℓ.env d t.1 t.2).lanes.testBit n
  rw [KLaunch.env_lanes,List.filter_eq_self.2 (by
    intro k hk
    apply decide_eq_true
    have := List.mem_range.mp hk
    have := t.2.isLt
    omega),sum_two_pow,Nat.testBit_two_pow_sub_one]
  exact decide_eq_true hn

theorem electReady {s : State} {a : Src Nat} {dst pred' : Nat}
    (whole : ℓ.nthreads % 32 = 0)
    (line : d.body[s.pc]? = some (none,.elect dst pred' a))
    (mask : s.val ((ℓ.prog d).env t) a = some full)
    (clean : s.fault = false) (eligible : ∃ z < 32, s.elected = none ∨ s.elected = some z) :
    Ready ((ℓ.prog d).env t) s := by
  apply Can.valid line rfl clean
  obtain ⟨z,hz,good⟩ := eligible
  have yes := present (t := t) (d := d) whole hz
  refine ⟨((fun _ => none,.num 0,.num 0),z),?_⟩
  simp [Instr.step,meetStep,Instr.mask,mask,good,yes,guard,full,Option.pure_def]
  split <;> exact ⟨_,_,rfl⟩

theorem Together.elect {dst pred' : Nat} {a : Src Nat}
    {wins : Fin ℓ.nctas × Fin ℓ.nthreads → Bool} (f : Together x u w p m c)
    (whole : ℓ.nthreads % 32 = 0) (met : (ℓ.prog d).Met runs) (win : Elections ℓ d runs wins)
    (site : d.body[p]? = some (none,.elect dst pred' a))
    (mask : ∀ y : Fin ℓ.nctas × Fin ℓ.nthreads, y.1.val = u → y.2.val / 32 = w →
      ∀ j, Frontier (x y) j p m c → j < (runs y).length →
        ((x y).st j).val ((ℓ.prog d).env y) a = some full)
    (ht : t.1.val = u) (hw : t.2.val / 32 = w) (b : Frontier (x t) i p m c) :
    Frontier (x t) (i+1) (p+1) (m+1) c ∧
      (i < (runs t).length → ((x t).st (i+1)).regs pred' = some (if wins t then 1 else 0) ∧
        ∃ z, ((x t).st (i+1)).regs dst = some z) := by
  let Q (y : Fin ℓ.nctas × Fin ℓ.nthreads) j :=
    ((x y).st (j+1)).pc = p+1 ∧ Clock ((x y).st (j+1)) (m+1) c ∧
      ((x y).st (j+1)).regs pred' = some (if wins y then 1 else 0) ∧
      ∃ z, ((x y).st (j+1)).regs dst = some z
  suffices done : i < (runs t).length → Q t i from
    ⟨b.next (by omega) (by omega) (fun h => ⟨(done h).1,(done h).2.1⟩),
      fun h => (done h).2.2⟩
  intro lt
  apply f.check (A := fun _ => True) (Q := Q) met _ ht hw b lt
  intro y hy yw j bound live
  obtain ⟨pc,clock⟩ := bound.active live
  have line := site
  rw [← pc] at line
  have ready := electReady whole line (mask y hy yw j bound live) clock.clean clock.eligible
  have hit := List.getElem?_eq_getElem live
  obtain ⟨⟨mt,v⟩,step⟩ := took line rfl clock.clean (ready.valid ((x y).step hit))
  have raw := step
  simp only [Instr.step,meetStep,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq] at step
  obtain ⟨_,_,_,_,_,_,_,_,_,_,step⟩ := step
  refine ⟨v,mt.1,?_,trivial,fun ok _ => ?_⟩
  · rw [ownAt,hit,← pc,← hy,← yw,← clock.word]
    split at step <;> rw [← (Prod.mk.inj step).1] <;> rfl
  rw [ok] at step
  have he := (Prod.mk.inj step).2
  have hf : ((x y).st (j+1)).fault = false := by rw [← he]; exact clock.clean
  obtain ⟨z,hz,elected,_,regs⟩ := win hit line raw hf
  exact ⟨by rw [← he]; exact congrArg Nat.succ pc,
    ⟨hf,by rw [← he]; exact congrArg Nat.succ clock.word,by rw [← he]; exact clock.round,
      z,hz,.inr elected⟩,by rw [regs]; simp; split <;> simp⟩

end Lachesis.Project
