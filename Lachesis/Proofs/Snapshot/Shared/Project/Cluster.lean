import Proofs.Snapshot.Shared.Project.Meeting

/-! # Explicit records of a split cluster barrier -/

namespace Lachesis.Project
open Warp Flow Front

variable {ℓ : KLaunch} {d : KDecoded}
  {runs : Fin ℓ.nctas × Fin ℓ.nthreads → List (StepOut Loc)}
  {x : ∀ t, Trace ((ℓ.prog d).env t) (runs t)}
  {t : Fin ℓ.nctas × Fin ℓ.nthreads}
  {p m c u w i j : Nat}

namespace Cluster

def line : Option Wr → Instr Nat
  | some o => .cluArrive o
  | none => .cluWait

def phase (ord : Option Wr) : Nat := if ord.isSome then 0 else 1

def access (env : Env Nat Loc) (c : Nat) (ord : Option Wr) (v : Val) : Ev Loc :=
  .acc ⟨[env.round (c/2)],match ord with
    | some o => .rmw (.strong (.relaxed,o) .cluster) .rendezvousArrive none v
    | none => .read (.strong .acquire .cluster) (.wait (.reached env.cluSize)) v⟩

private theorem issued {e : Env Nat Loc} {s z : State} {r : StepOut Loc} {ord : Option Wr}
    (clock : Clock s m c) (ph : c % 2 = phase ord)
    (site : e.code[s.pc]? = some (none,line ord))
    (step : Issued e s r z) :
    ∃ ins, (r.own[0]?).bind (·[0]?) = some (.meet (e.meet m) ⟨s.pc,0⟩ ins) ∧
      (MeetOk s ins → z.pc = s.pc + 1 ∧ Clock z (m+1) (c+1) ∧
        ∃ v, (r.own[2]?).bind (·[0]?) = some (access e c ord v)) := by
  have ready : Ready e s := by
    apply Can.valid site rfl clock.clean
    cases ord <;> refine ⟨((fun _ => none,.num 0,.num 0),.num 0),?_⟩ <;>
      simp [line,Instr.step,meetStep,Instr.mask,TState.val,guard,clock.round,ph,phase,full,Option.pure_def]
    all_goals split <;> exact ⟨_,_,rfl⟩
  obtain ⟨choice,h⟩ := took site rfl clock.clean (ready.valid step)
  cases ord
  all_goals
    obtain ⟨mt,v⟩ := choice
    simp only [line,Instr.step,meetStep,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq] at h
    obtain ⟨_,_,_,_,_,_,_,_,h⟩ := h
    refine ⟨mt.1,?_,fun ok => ?_⟩
    · rw [← clock.word]
      split at h <;> cases h <;> rfl
    rw [ok] at h
    cases h
    exact ⟨rfl,⟨clock.clean,congrArg Nat.succ clock.word,congrArg Nat.succ clock.round,clock.eligible⟩,
      v,by rw [← clock.round]; rfl⟩

end Cluster

theorem Together.cluster {ord : Option Wr} (f : Together x u w p m c)
    (met : (ℓ.prog d).Met runs) (ph : c % 2 = Cluster.phase ord)
    (site : d.body[p]? = some (none,Cluster.line ord))
    (ht : t.1.val = u) (hw : t.2.val / 32 = w) (b : Frontier (x t) i p m c) :
    Frontier (x t) (i+1) (p+1) (m+1) (c+1) ∧
      (i < (runs t).length → ∃ v,
        ownAt runs t i 2 0 = some (Cluster.access ((ℓ.prog d).env t) c ord v)) := by
  let Q (y : Fin ℓ.nctas × Fin ℓ.nthreads) j :=
    ((x y).st (j+1)).pc = p+1 ∧ Clock ((x y).st (j+1)) (m+1) (c+1) ∧
      ∃ v, ownAt runs y j 2 0 = some (Cluster.access ((ℓ.prog d).env y) c ord v)
  suffices done : i < (runs t).length → Q t i from
    ⟨b.next (by omega) (by omega) (fun h => ⟨(done h).1,(done h).2.1⟩),
      fun h => (done h).2.2⟩
  intro lt
  apply f.check (A := fun _ => True) (Q := Q) met _ ht hw b lt
  intro y hy yw j bound live
  obtain ⟨pc,clock⟩ := bound.active live
  have line := site
  rw [← pc] at line
  have hit := List.getElem?_eq_getElem live
  obtain ⟨ins,atMeet,respond⟩ := Cluster.issued clock ph line ((x y).step hit)
  refine ⟨0,ins,?_,trivial,fun ok _ => ?_⟩
  · rw [ownAt,hit,← pc,← hy,← yw]; exact atMeet
  obtain ⟨after,clock',v,ev⟩ := respond ok
  exact ⟨after.trans (congrArg Nat.succ pc),clock',v,by rw [ownAt,hit]; exact ev⟩

end Lachesis.Project
