import Kernels.GemmFp4.Stall
import Kernels.GemmFp4.Crew
import Kernels.GemmFp4.Writers

/-! # Checked control up to and including the instruction that waits -/
namespace Lachesis.GemmFp4
open Front Static
open Flow (State Took)
set_option maxRecDepth 30000
set_option maxHeartbeats 2000000
variable {ℓ : KLaunch}

/-- Every successful prefix of a lane in the admitted events is a prefix of
its symbolic path. There is no failure in it, and there is a next step
unless the lane has exited. -/
theorem checked_prefix (a : ℓ.Admits text.program) (h : Contract ℓ text.program)
    {issued : Thread ℓ → List (StepOut Loc)} {E : Type} {X : Exec (ids (Thread ℓ) Nat Nat Loc) E}
    (hi : (ℓ.prog text.program).Issued issued)
    {stop : Thread ℓ → Nat} (hx : Window ℓ text.program issued X stop) (ad : X.Admitted) (t : Thread ℓ)
    {rs : List (StepOut Loc)} (sub : rs <+: issued t) (limit : rs.length ≤ stop t)
    (x : Flow.Tape ((ℓ.prog text.program).env t) rs) :
    Answers 0 t (wins ℓ t) x ∧ rs.length ≤ (tape t (wins ℓ t)).length ∧
      ¬Prog.Halt ((ℓ.prog text.program).env t) rs (x.st rs.length) := by
  have w := writers h a hi hx ad
  have p := ordered h hx ad (participants h a hi hx ad)
  have all := answers h a hi hx ad t _ sub limit x (.inl (handles h hx ad w p))
  exact ⟨all,thread_checked h a t _ x all⟩


namespace Stall
variable (a : ℓ.Admits text.program) (h : Contract ℓ text.program) (C : Stall ℓ)

/-- A stopped lane is waiting at the indicated slot on its actual
symbolic path. The calls before it have returned. -/
structure Paused (t : Thread ℓ) (c : Slot) (k : Nat) : Prop where
  here : (tape t (wins ℓ t))[C.stop t]? = some c
  wait : ∃ (b : C.E) (j : Nat) (y : Access Loc Empty .thread), C.X.WaitsAt C.D b ∧
    C.X.ev b = .own t (t,C.stop t) k (.acc y) ∧ y.op.blocks ∧
    ∃ (r : StepOut Loc) (s z : State), (C.runs t)[C.stop t]? = some r ∧
      (r.own[k]?).bind (·[j]?) = some (.acc y) ∧
      s.meets = (beats ((tape t (wins ℓ t)).take (C.stop t))).length ∧
      Valid ((ℓ.prog text.program).env t) s r z ∧
      c.At ((ℓ.prog text.program).env t) s ∧ Took ((ℓ.prog text.program).env t) s (callAt t c.spot (data s)) r z ∧
      (s.pc ≤ 146 → s.clu = countAt s.pc)

include a h C

theorem at_front (t : Thread ℓ) : (C.stop t = (C.runs t).length ∧ C.stop t = (tape t (wins ℓ t)).length) ∨
    (C.stop t < (C.runs t).length ∧ ∃ c k, C.Paused t c k) := by
  rcases C.atStop t with ⟨b,k,x,wait,ev⟩ | ⟨_,end_,s,run,last⟩
  · obtain ⟨n,j,r,eq,row,hit⟩ := C.exec.upTo.own_at ev
    cases eq
    have lt := (List.getElem?_eq_some_iff.mp row).1
    obtain ⟨s,run⟩ := C.run.1 t
    obtain ⟨y,_⟩ := Flow.of_run run
    obtain ⟨p,end_⟩ := Flow.of_run (y.prior lt.le)
    have len : ((C.runs t).take (C.stop t)).length = C.stop t := List.length_take_of_le lt.le
    have ans := (checked_prefix a h C.run.issued C.window C.admitted t
      (List.take_prefix _ _) len.le p).1
    have v := y.step row
    rw [← end_] at v
    obtain ⟨c,now,at_⟩ := next_slot h a ans v
    have block := wait.2.1
    cases x <;> simp [Exec.blocks,Exec.acc?,ev] at block
    rename_i op
    have took : Took ((ℓ.prog text.program).env t) (p.st ((C.runs t).take (C.stop t)).length)
        (callAt t c.spot (data (p.st ((C.runs t).take (C.stop t)).length))) r (y.st (C.stop t+1)) := by
      rcases tape_call h a (List.mem_of_getElem? now) with no|yes
      · have none' := at_.2
        simp only [no] at none'
        have eq := none'.2 _ _ v
        simp [eq] at hit
      have hi := yes (p.st ((C.runs t).take (C.stop t)).length)
      obtain ⟨_,op,hm⟩ := Option.bind_eq_some_iff.mp hi
      have line := at_.2
      simp only [op] at line
      obtain ⟨_,_,_,e,iff⟩ := line
      obtain rfl := Option.some.inj (hm.symm.trans e)
      exact (iff _ _).mp v
    have step := slot_steps h a t (wins ℓ t) p ans
    have state := kept (List.getElem?_eq_some_iff.mp now).1.le
      (fun m small _ hm => (step _ small.le _ hm).2 small)
    refine .inr ⟨lt,c,k,by rwa [len] at now,b,j,op,wait,ev,block,r,_,_,row,hit,?_,v,at_,took,state.2⟩
    have path := follows h a t (wins ℓ t) p
    have count := beats_count path (m := ((C.runs t).take (C.stop t)).length) (List.getElem?_eq_some_iff.mp now).1.le
      (fun m small _ hm => (step _ small.le _ hm).2 small)
    exact count.trans (by rw [len])
  refine .inl ⟨end_,?_⟩
  obtain ⟨y,rfl⟩ := Flow.of_run run
  obtain ⟨ans,le,_⟩ := checked_prefix a h C.run.issued C.window C.admitted t
    ⟨[],List.append_nil _⟩ end_.ge y
  rw [end_]
  refine le.eq_of_not_lt fun lt => ?_
  obtain ⟨r,z,v⟩ := (slot_steps h a t (wins ℓ t) y ans _ le_rfl _ (List.getElem?_eq_getElem lt)).1
  exact last r z v

theorem suspended : ∃ t c k, C.Paused t c k := by
  obtain ⟨t,lt⟩ := C.waiting
  exact ⟨t,((C.at_front a h t).resolve_left (fun eq => lt.ne eq.1)).2⟩

end Stall
end Lachesis.GemmFp4
#print axioms Lachesis.GemmFp4.Stall.suspended
