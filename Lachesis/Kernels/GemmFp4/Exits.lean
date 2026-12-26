import Kernels.GemmFp4.Starts

/-! # The final call of each lane -/
namespace Lachesis.GemmFp4
open Front Static Warp Exec Stall
set_option maxRecDepth 5000
set_option maxHeartbeats 2000000
variable {ℓ : KLaunch} {E : Type} {X : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {runs : Thread ℓ → List (StepOut Loc)} {e f g w : E}
  {u i n m : Nat} {t : Thread ℓ} {c : Slot} {name : E → Name (Thread ℓ) Loc}
  (a : ℓ.Admits text.program) (h : Contract ℓ text.program) (hr : (ℓ.prog text.program).Runs runs)
  (hx : (ℓ.prog text.program).Executes runs X) (ad : X.Admitted)
  (named : ∀ e, (ℓ.prog text.program).evAt runs (name e) = some ((X.ev e).mapE name))


noncomputable def Role.leaves (r : Role) : Bool := (r.legs.tail.calls).all (decide <| · ≤ 883)

theorem Role.Ok.leaves {r : Role} (ok : r.Ok) : r.leaves = true := by by_roles ok

/-- **Every thread's last call is its exit.** -/
theorem exit_last (t : Thread ℓ) (win : Bool) : Made t win (farewell t 883) ∧ ∀ p, Made t win p → p.pc ≠ 883 → p < farewell t 883 := by
  refine ⟨(made_iff (by decide : 883 ∈ control)).mpr (.inr (.inr ⟨rfl,rfl⟩)),fun p made ne => ?_⟩
  rcases made_legs.mp made with ⟨e,_⟩ | ⟨i,_,⟨e,_⟩ | ⟨k,_,e,_⟩ | ⟨e,_⟩⟩ | ⟨e,line⟩
  on_goal 5 => have := of_decide_eq_true (List.all_eq_true.mp (Contract.kind_role t win).leaves _ line)
  all_goals rw [e]; earlier


def Finishes (ℓ : KLaunch) (runs : Thread ℓ → List (StepOut Loc)) : Prop :=
  ∀ t, (runs t).length = (tape t (wins ℓ t)).length

variable (done : Finishes ℓ runs)
include a h hr hx ad done

theorem complete_call {p : Spot} (made : Made t (wins ℓ t) p) :
    ∃ (j : Nat) (d : Slot), ∃ r s z, j < (runs t).length ∧ (tape t (wins ℓ t))[j]? = some d ∧
      d.op.isSome ∧ d.spot = p ∧ (runs t)[j]? = some r ∧ r.fails = false ∧
      Flow.Took ((ℓ.prog text.program).env t) s (callAt t p (data s)) r z := by
  obtain ⟨d,mem,op,rfl⟩ := made
  obtain ⟨j,hit⟩ := List.mem_iff_getElem?.mp mem
  have lt : j < (runs t).length := by rw [done t]; exact (List.getElem?_eq_some_iff.mp hit).1
  obtain ⟨r,s,z,row,ok,took⟩ := (Window.full hx).passed h a hr ad lt le_rfl hit op
  exact ⟨j,d,r,s,z,lt,hit,op,rfl,row,ok,took⟩

theorem exits {k : Nat} {x : Ev Loc} (slot : (tape t (wins ℓ t))[m]? = some c)
    (op : c.op.isSome) (ne : c.spot.pc ≠ 883) (ev : X.ev e = .own t (t,m) k x) :
    ∃ f j, X.ev f = .own t (t,j) 0 .exit ∧ X.ctaOf f = t.1.val ∧ X.po e f := by
  obtain ⟨last,le⟩ := exit_last t (wins ℓ t)
  obtain ⟨j,d,r,s,z,_,hit,_,dp,row,_,told,pick,step⟩ := complete_call a h hr hx ad done last
  change Instr.step _ _ _ _ .exit = _ at step
  simp [Instr.step] at step
  obtain ⟨rfl,_⟩ := step
  obtain ⟨f,hf⟩ := hx.own_event (t := t) (i := j) (k := 0) (j := 0) (x := .exit) (by rw [ownAt,row]; rfl)
  have lt := le c.spot ⟨_,List.mem_of_getElem? slot,op,rfl⟩ ne
  rw [← dp] at lt
  exact ⟨f,j,hf,hx.own_cta hf,hx.upTo.order ev hf (.inl ((sorted_index (tape_sorted _ _) slot hit).1.mp lt))⟩

theorem waits_before_exit {k : Nat} {x : Ev Loc} (slot : (tape t (wins ℓ t))[m]? = some c)
    (op : c.op.isSome) (ne : c.spot.pc ≠ 883) (ev : X.ev e = .own t (t,m) k x)
    (blocks : X.IsWait e) (before : X.Before w e) :
    ∃ f, X.IsExit f ∧ X.ctaOf f = t.1.val ∧ X.Before w f := by
  obtain ⟨f,_,he,cta,po⟩ := exits a h hr hx ad done slot op ne ev
  refine ⟨f,⟨_,_,_,he⟩,cta,before.tail (.inl (.inl ⟨blocks,po,.inr
    ⟨.inr (.inr (.inr ⟨_,_,_,he⟩)),.inr (.inl fun no => ?_)⟩⟩))⟩
  exact absurd no.1 (by simp [Exec.Writes,Exec.acc?,he])

end Lachesis.GemmFp4
#print axioms Lachesis.GemmFp4.exits
