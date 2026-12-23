import Proofs.Snapshot.Shared.Project.Frontier
import Proofs.Exist.SingleLine

/-! # Skip any control flow that preserves the meeting clocks -/

namespace Lachesis.Project
open Warp Flow

variable {L : Type} [DecidableEq L] {e : Env Nat L} {rs : List (StepOut L)}
  {x : Trace e rs} {p q i j m c : Nat}

def localClock : Instr Nat → Bool
  | .ld .. | .ldNc .. | .alu .. | .bra .. | .fence .. | .mbInit .. | .prefetchMap .. |
    .st .. | .mbInval .. | .mapa .. | .activemask .. => true
  | _ => false

omit [DecidableEq L] in
private theorem keeps {s z : State} {r : StepOut L} {o : Instr Nat} {a : Choice o}
    (localStep : localClock o) (step : Instr.step e s o a = some (r,z)) :
    z.fault = s.fault ∧ z.meets = s.meets ∧ z.clu = s.clu ∧ z.elected = s.elected := by
  cases o <;> try contradiction
  all_goals
    simp only [Instr.step,loadStep,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq,Prod.mk.injEq] at step
    repeat first | obtain ⟨_,_,step⟩ := step | obtain ⟨_,step⟩ := step
    first | exact ⟨rfl,rfl,rfl,rfl⟩ |
      simp [TState.adv,(Exist.Single.registerClocks _ _ _ _).2]

omit [DecidableEq L] in
theorem Clock.preserve {s z : State} {r : StepOut L} {g : Guard Nat} {o : Instr Nat}
    (clock : Clock s m c) (site : e.code[s.pc]? = some (g,o)) (plain : localClock o)
    (issued : Issued e s r z) : Clock z m c := by
  rcases issued with valid | ⟨_,_,past⟩
  · unfold Valid at valid
    rw [site] at valid
    rcases post_of_step valid with ⟨_,a,step⟩ | ⟨_,_,rfl⟩
    · obtain ⟨hf,hm,hc,he⟩ := keeps plain step
      exact ⟨hf.trans clock.clean,hm.trans clock.word,hc.trans clock.round,he.symm ▸ clock.eligible⟩
    exact ⟨clock.clean,clock.word,clock.round,clock.eligible⟩
  rw [past.1]
  exact ⟨rfl,by simp [TState.clearFault,clock.clean,clock.word],clock.round,clock.eligible⟩

def gap (a b : Nat) (code : List Line) : Bool :=
  intact a b [] code && ((code.drop a).take (b-a)).all (fun l => localClock l.2)

theorem Frontier.gapTo (f : Frontier x i p m c) (g : gap p q e.code) :
    ∃ j, i ≤ j ∧ Frontier x j q m c := by
  obtain ⟨ok,all⟩ := Bool.and_eq_true_iff.mp g
  have pq := of_decide_eq_true (Bool.and_eq_true_iff.mp ok).1
  by_cases done : rs.length ≤ i
  · exact ⟨i,le_rfl,fun _ l r => (f.before l r).trans_le pq,
      fun eq => (f.last eq).trans pq,f.stopped,fun lt => (done.not_gt lt).elim⟩
  obtain ⟨pc,clock⟩ := f.active (by omega)
  obtain ⟨j,part,_⟩ := x.cross (i := i) ok (fun _ => ⟨pc.ge,pc.le.trans pq⟩)
  have survive (k) (lo : i ≤ k) (hi : k ≤ j) (le : k ≤ rs.length) : Clock (x.st k) m c := by
    induction k, lo using Nat.le_induction with
    | base => exact clock
    | succ k h ih =>
      have step := x.step (List.getElem?_eq_getElem (show k < rs.length from le))
      obtain ⟨a,b,site,_⟩ := step.frame
      obtain ⟨l,bnd⟩ := part.inside h hi (by omega)
      apply (ih (by omega) (by omega)).preserve site _ step
      have mem : (a,b) ∈ (e.code.drop p).take (q-p) := by
        apply List.mem_of_getElem? (i := (x.st k).pc-p)
        rw [List.getElem?_take_of_lt (by omega),List.getElem?_drop,Nat.add_sub_of_le l,site]
      exact List.all_eq_true.mp all _ mem
  refine ⟨j,part.le,?_,fun h => (part.endAt h.le).le,?_,fun lt =>
    ⟨part.endAt lt.le,survive j part.le le_rfl lt.le⟩⟩
  · intro k lt le
    rcases lt_or_ge k i with l | l
    · exact (f.before l le).trans_le pq
    exact (part.inside l lt le).2
  intro le
  have final := survive rs.length (by omega) le le_rfl
  simp [final.clean,final.word]

end Lachesis.Project
