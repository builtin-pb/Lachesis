import Kernels.GemmFp4.HeapSafe
import Kernels.GemmFp4.CellsTenure
import Kernels.GemmFp4.Wait
import Kernels.GemmFp4.Launches

/-!
# FlashInfer's 4-bit matrix product on a B300: the claim, proved

`Text.lean` has the text, `Contract.lean` the contract, `Launches.lean` three launches that it admits, `Results.lean` what the product computes. Below is why every launch is safe and some run of it comes to its end.

1. **A lane does what a list says** (`Tape.lean`), one for each of its 16 roles, the sizes of the launch and what `elect` answers. `defined`: no lane fails at any line, not even in a history that goes on past a failure. `bounded`: no run is longer than its lists. `complete_path`: in a complete run each lane has gone through the whole of its list.
2. **No wait is stuck** (`no_hangs`). Of the waits of a stall take the earliest in the lists' order (`Stall.lean`). It is not at a meeting of the warp, the block or the cluster, nor for Tensor Memory to be granted or freed, nor at one of the thirteen places that poll a barrier's phase: there `Window.seeded` and `Window.rules` say that the barrier was set up, that nobody else uses it, and that the arrivals and bytes it waits for are done (`Phases.lean`).
3. **Tensor Memory is had and given back.** One lane of block 0 takes all 512 columns. Every lane reads the shared base behind a wait for all 160 arrivals, and the other block reads it before it hands the byte on. What the blocks do in each other's memory falls within that block's life.
4. **Each place is used in turns.** The five stages of operands: a stage is full in both blocks before it is multiplied, for which a warp of the second tells the first, and a loader fills it anew only after it has heard its last landing and the products' commit (`ring_safe`). The accumulators and scales in Tensor Memory: each access lies between grant and release and reads what was written (`Cells.tenure`, `Cells.race`). The four store buffers: barriers and proxy fences stand between a store and its copy, and a wait for the group of copies before the next use (`Stage.soft_safe`).
5. So every run is safe (`safe`), and since the kernel is safe some run comes to its end, by the library's theorem (`realizable_of_safe`).
-/

namespace Lachesis.GemmFp4
open Front
set_option maxRecDepth 30000
set_option maxHeartbeats 2000000

private theorem uniform {T : Type} [Fintype T] (f : T → Bool → Nat) :
    ∃ bound, ∀ t b, f t b ≤ bound := by
  let len := fun p : T × Bool => f p.1 p.2
  exact ⟨Finset.univ.sup len,fun t b => Finset.le_sup (f := len) (Finset.mem_univ (t,b))⟩

variable {ℓ : KLaunch}

/-- No lane can be the first to fail, including a failure followed by further records. -/
theorem defined (a : ℓ.Admits text.program) (h : Contract ℓ text.program) :
    ¬(ℓ.prog text.program).Undefined := by
  intro bad
  obtain ⟨runs,stuck,issued,each,hi,E,X,hx,ad⟩ := bad.first
  obtain ⟨t,s,run,halt⟩ := stuck
  obtain ⟨_,tail,_,eq,_⟩ := each t
  obtain ⟨x,eq'⟩ := Flow.of_run run
  exact (checked_prefix a h hi (Window.full hx) ad t ⟨tail,eq.symm⟩ (by rw [eq,List.length_append]; omega) x).2.2 (eq'.symm ▸ halt)

/-- The host determines a finite bound, uniform over runs and election outcomes. -/
theorem bounded (a : ℓ.Admits text.program) (h : Contract ℓ text.program) :
    ∃ n, ∀ runs, (ℓ.prog text.program).Issued runs → ∀ (E : Type) (X : Exec _ E),
      (ℓ.prog text.program).Executes runs X → X.Admitted → ∀ t, (runs t).length ≤ n := by
  obtain ⟨bound,le⟩ := uniform fun (t : Thread ℓ) win => (tape t win).length
  refine ⟨bound,fun runs hi E X hx ad t => ?_⟩
  obtain ⟨s,run⟩ := (hi.runs (defined a h) hx ad).1 t
  obtain ⟨x,_⟩ := Flow.of_run run
  exact (checked_prefix a h hi (Window.full hx) ad t ⟨[],List.append_nil _⟩ le_rfl x).2.1.trans (le t _)

/-- At completion every slot is present, with its call and register reply. -/
theorem complete_path (a : ℓ.Admits text.program) (h : Contract ℓ text.program)
    {runs : Thread ℓ → List (StepOut Loc)} {E : Type} {X : Exec (ids (Thread ℓ) Nat Nat Loc) E}
    (hr : (ℓ.prog text.program).Runs runs) (done : (ℓ.prog text.program).Complete runs)
    (hx : (ℓ.prog text.program).Executes runs X) (ad : X.Admitted) (t : Thread ℓ) :
    ∃ x : Flow.Tape ((ℓ.prog text.program).env t) (runs t),
      (runs t).length = (tape t (wins ℓ t)).length ∧
      ∀ (m : Nat) (c : Static.Slot), (tape t (wins ℓ t))[m]? = some c →
        c.At ((ℓ.prog text.program).env t) (x.st m) ∧ c.Good x m := by
  obtain ⟨s,run,out⟩ := done.run (done.not_cancels no_cancel) t
  obtain ⟨x,rfl⟩ := Flow.of_run run
  obtain ⟨ans,le,_⟩ := checked_prefix a h hr.issued (Window.full hx) ad t ⟨[],List.append_nil _⟩ le_rfl x
  have step := slot_steps h a t (wins ℓ t) x ans
  have eq := le.eq_of_not_lt fun lt => by
    obtain ⟨r,z,v⟩ := (step _ le_rfl _ (List.getElem?_eq_getElem lt)).1
    unfold Exited at out
    rw [Valid,out] at v
    exact v
  refine ⟨x,eq,fun m c hit => ?_⟩
  have good : ∀ (j : Nat) (b : Static.Slot), (tape t (wins ℓ t))[j]? = some b → b.Good x j := by
    intro j b at_
    have l : j < (runs t).length := by rw [eq]; exact (List.getElem?_eq_some_iff.mp at_).1
    exact (step _ l.le _ at_).2 l
  have at_ := (follows h a t (wins ℓ t) x).1 _ _ hit fun j _ b e => by
    rw [Nat.zero_add]
    exact good _ _ e
  rw [Nat.zero_add] at at_
  exact ⟨at_,good m c hit⟩

theorem no_hangs (a : ℓ.Admits text.program) (h : Contract ℓ text.program) :
    ¬(ℓ.prog text.program).Hangs := by
  intro hang
  obtain ⟨C⟩ := Stall.exists_of_hangs hang
  obtain ⟨t,c,k,first⟩ := C.earliest a h
  exact (first.sites a h).elim (first.no_cluster a h) fun rest =>
    rest.elim (first.no_bar a h) fun rest => rest.elim (first.no_tensor a h) (first.no_parity a h)

theorem safe (a : ℓ.Admits text.program) (h : Contract ℓ text.program) : (ℓ.prog text.program).Safe := by
  obtain ⟨n,le⟩ := bounded a h
  refine Prog.safe_of (defined a h) ⟨n,fun runs hr E X hx ad ok =>
    ⟨le runs hr.issued E X hx ad,?_⟩⟩ (no_hangs a h)
  · have finished (done : (ℓ.prog text.program).Complete runs) : Finishes ℓ runs :=
      fun t => (complete_path a h hr done hx ad t).choose_spec.1
    have cells : ∀ {y l}, ¬X.IsInit y → X.IsMemOp y → X.In y l →
        Secure X l ((ℓ.prog text.program).Complete runs) := by
      intro y l real mem here
      rcases area a h hr hx ad real mem here with store|count|⟨u,o,rfl,lo⟩
      · rcases store with soft | other
        · exact secure_soft a h hr hx ad soft (Stage.soft_safe a h hr hx ad soft) fun done _ => soft_life a h hr hx ad (finished done) soft
        rcases other with cell|⟨u,rfl|rfl⟩
        · obtain ⟨nm,inj,total,named,_⟩ := id hx
          obtain ⟨u,i,n,rfl⟩ := cell
          have tn := Cells.tenure a h hr hx ad named inj total
          exact secure_cell a h hr hx ad named inj tn
            (Cells.race a h hr hx ad named inj total tn) fun done _ => cell_life a h hr hx ad (finished done)
        · exact secure_hand a h hr hx ad fun done _ => hand_life a h hr hx ad (finished done)
        refine secure_pool a h hr hx ad (fun hi => pool_valid a h hr hx ad hi) ?_
        intro done w
        exact pool_empty a h hr hx ad (finished done)
      · cases l <;> try contradiction
        all_goals first | exact secure_meet hr hx ad _ _ _ _ | exact secure_cluster hr hx ad _ _ | exact secure_bar a h hr hx ad _ _
      exact secure_phase a h hr hx ad lo fun done _ => phase_life a h hr hx ad (finished done) lo
    obtain ⟨race,init,valid,finish⟩ := checked hx ad (empty_safe a h hr hx ad) cells
    have good : ¬X.Wrong := by
      rintro (bad|⟨i,bad⟩|bad|bad|bad|bad)
      · exact race bad
      · exact init i bad
      · exact no_unwaited a h hr hx ad bad
      · exact valid bad
      · exact hx.noRetryCancel no_cancel hr.1 bad
      exact ok bad
    refine ⟨good,fun done => ?_⟩
    obtain ⟨life,leak⟩ := finish done
    rintro (bad|⟨y,l,remote,out⟩|bad)
    · exact good bad
    · exact out (life _ _ (remote.resolve_right (hx.noCancelIn no_cancel hr.1 y l)))
    exact leak bad

theorem claim : KernelClaim text Contract := by
  obtain ⟨ha, hc, -⟩ := launches _ List.mem_cons_self
  refine ⟨_, text.decoded, by decide +kernel, ⟨_, ha, hc⟩, fun ℓ a c => ?_⟩
  have hs := safe a c
  exact ⟨hs, realizable_of_safe a c text.decoded hs⟩

end Lachesis.GemmFp4
#print axioms Lachesis.GemmFp4.no_hangs
#print axioms Lachesis.GemmFp4.defined
#print axioms Lachesis.GemmFp4.bounded
#print axioms Lachesis.GemmFp4.complete_path
#print axioms Lachesis.GemmFp4.claim
