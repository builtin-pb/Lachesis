import Kernels.GemmFp4.Concord

/-! # The checked prefix before the address is published -/
namespace Lachesis.GemmFp4
open Front Static Warp
open Flow (State Took)
set_option maxRecDepth 30000
set_option maxHeartbeats 1500000

variable {ℓ : KLaunch} {t : Thread ℓ} {rs : List (StepOut Loc)}
  {issued : Thread ℓ → List (StepOut Loc)} {E : Type} {X : Exec (ids (Thread ℓ) Nat Nat Loc) E}

/-- All records before the first barrier 2 or stop are successful, including an
allocation if reached. The tail, if present, starts with that barrier or with a lane's suspended instruction. -/
theorem before (h : Contract ℓ text.program) (a : ℓ.Admits text.program)
    (hi : (ℓ.prog text.program).Issued issued)
    {stop : Thread ℓ → Nat} (hx : Window ℓ text.program issued X stop) (ad : X.Admitted) (t : Thread ℓ) :
    ∃ ps tail, ∃ x : Flow.Tape ((ℓ.prog text.program).env t) ps,
      issued t = ps ++ tail ∧ Early t (x.st ps.length).meets ∧ Answers 0 t (wins ℓ t) x ∧
      (tail = [] ∨ ∃ r rest z u, tail = r :: rest ∧
        (((x.st ps.length).pc = 366 ∨ (x.st ps.length).pc = 647) ∨ ps.length = stop t) ∧
        Valid ((ℓ.prog text.program).env t) (x.st ps.length) r z ∧
        Issues ((ℓ.prog text.program).env t) z rest u) := by
  obtain ⟨u,all⟩ := hi.1 t
  suffices split : ∀ tail ps s, issued t = ps ++ tail →
      Run ((ℓ.prog text.program).env t) ((ℓ.prog text.program).env t).start ps s →
      Early t s.meets → ps.length ≤ stop t → Issues ((ℓ.prog text.program).env t) s tail u →
      ∃ ps tail, ∃ x : Flow.Tape ((ℓ.prog text.program).env t) ps,
        issued t = ps ++ tail ∧ Early t (x.st ps.length).meets ∧ Answers 0 t (wins ℓ t) x ∧
        (tail = [] ∨ ∃ r rest z u, tail = r :: rest ∧
          (((x.st ps.length).pc = 366 ∨ (x.st ps.length).pc = 647) ∨ ps.length = stop t) ∧
          Valid ((ℓ.prog text.program).env t) (x.st ps.length) r z ∧
          Issues ((ℓ.prog text.program).env t) z rest u) from
    split _ [] _ rfl rfl (fun _ lt => False.elim (Nat.not_lt_zero _ lt)) (Nat.zero_le _) all
  intro tail
  induction tail with
  | nil =>
    intro ps s eq run early room _
    obtain ⟨x,rfl⟩ := Flow.of_run run
    exact ⟨ps,[],x,eq,early,answers h a hi hx ad t ps ⟨_,eq.symm⟩ room x (.inr early),.inl rfl⟩
  | cons r rest ih =>
    rintro ps s eq run early room ⟨z,next,more⟩
    obtain ⟨x,rfl⟩ := Flow.of_run run
    have good := answers h a hi hx ad t ps ⟨_,eq.symm⟩ room x (.inr early)
    have v := next.resolve_right fun fail => (thread_checked h a t _ x good).2 (.inl fail.noStep)
    by_cases last : ps.length = stop t
    · exact ⟨ps,r :: rest,x,eq,early,good,.inr ⟨r,rest,z,u,rfl,.inr last,v,more⟩⟩
    by_cases later : Early t z.meets
    · exact ih (ps ++ [r]) z (by simp [eq]) (run.snoc v) later (by simp; omega) more
    refine ⟨ps,r :: rest,x,eq,early,good,.inr ⟨r,rest,z,u,rfl,.inl ?_,v,more⟩⟩
    by_contra! notGate
    apply later
    intro m lt p hit
    have met := (next_meets next).1
    by_cases prev : m < (x.st ps.length).meets
    · exact early m prev p hit
    split at met
    next seen =>
      obtain ⟨l,o,ins,hm⟩ := seen
      obtain ⟨q,hq,eq',_⟩ := seat h a good v hm
      have same : m = (x.st ps.length).meets := by omega
      rw [same] at hit
      obtain rfl := Option.some.inj (hit.symm.trans hq)
      obtain ⟨_,_,_,facts⟩ := stepFacts v
      rw [← eq',(facts.meet _ _ _ hm).2.2.2.1]
      exact notGate
    omega

end Lachesis.GemmFp4
#print axioms Lachesis.GemmFp4.before
