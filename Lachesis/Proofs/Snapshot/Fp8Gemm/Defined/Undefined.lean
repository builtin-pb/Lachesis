import Proofs.Snapshot.Fp8Gemm.Defined.Early
import Proofs.Snapshot.Fp8Gemm.Defined.Runs
import Proofs.Snapshot.Fp8Gemm.Defined.Every
import Proofs.Snapshot.Fp8Gemm.Grant.Address

/-! # The kernel is never undefined

First every thread steps up to its load of the allocation's address, so the address is published and reads 0. With it
every reached state has a step. A stuck thread's run is the beginning of the records it issued, so it stops at a state
of this view, which has a step or has exited. -/
namespace Lachesis.Gemm.Defined
open Front Project Project.Defined Flow

variable {ℓ : KLaunch} {a b c : Nat} {E : Type}
  {runs : Thread ℓ → List (StepOut Loc)} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {h : Host ℓ program a b c} (v : View h runs G) (events : (ℓ.prog program).Executes runs G)
  (all : Total (ℓ.prog program) runs v.name) (sch : (ℓ.prog program).Scheduled runs) {t : Thread ℓ} {k : Nat}
local notation "X" => v.run t
local notation "L" => List.length (runs t)

include events all in
theorem calm (live : k ≤ L) (soon : ¬Late ((X).st k).pc) : ((X).st k).fault = false := by
  refine faultless v events all t live fun d load e entered lo hi mem => ?_
  have spots := (by decide : ∀ p ∈ meetings, p ≤ 713 ∨ 810 ≤ p ∧ p < 853 ∨ 1084 ≤ p ∧ p < 1130 ∨ 818 < p ∧ p ≤ 1081 ∨ 1087 < p ∧ p ≤ 1852) _ mem
  unfold Late at soon
  cases d with
  | loader => exact (load rfl).elim
  | mma =>
    change 810 ≤ _ at lo; change _ ≤ 1081 at hi
    exact setup.clean v (.inl rfl) e live entered (by omega) (by change _ < 853; omega)
  | output =>
    change 1084 ≤ _ at lo
    exact setup.clean v (.inr rfl) e live entered (by omega) (by change _ < 1130; omega)

/-- A thread that issued a record at `j` had not exited. -/
theorem moving {j : Nat} (lt : j < L) : ¬Exited ((ℓ.prog program).env t) ((X).st j) := by
  rcases (X).step (List.getElem?_eq_getElem lt) with valid|⟨no,_⟩
  · intro gone
    obtain ⟨_,_,_,line,_⟩ := Warp.stepFacts valid
    cases gone.symm.trans line
  exact no.1

include events all sch in
/-- A thread steps as long as it has not come to a use of the address. -/
theorem before (live : k ≤ L) (soon : ∀ j ≤ k, Ready ((ℓ.prog program).env t) ((X).st j) ∨ ¬Late ((X).st j).pc) :
    Exited ((ℓ.prog program).env t) ((X).st k) ∨ Ready ((ℓ.prog program).env t) ((X).st k) := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases soon k le_rfl with r|low
    · exact .inr r
    refine every v all sch live (fun j lt => (ih j lt (by omega) fun i le => soon i (by omega)).resolve_left (moving v (by omega)))
      (fun j le => ?_) (fun late => (low late).elim)
    rcases soon j le with r|low
    · exact Ready.clean r
    exact calm v events all (by omega) low

/-- The lines that publish and load the address. -/
def publish : List Nat := [813,814,817,818,1086,1087]

theorem publish.soon {p : Nat} (six : p ∈ publish) : ¬Late p ∧ (p ≤ 818 ∨ 1086 ≤ p ∧ p ≤ 1087) := by
  simp only [publish,List.mem_cons,List.not_mem_nil,or_false] at six
  unfold Late
  omega

include events all sch in
theorem published (lt : k < L) (six : ((X).st k).pc ∈ publish) : Ready ((ℓ.prog program).env t) ((X).st k) := by
  rcases publish.soon six with ⟨-,small|⟨ge,le'⟩⟩
  · refine (before v events all sch lt.le fun j le => .inr ?_).resolve_left (moving v lt)
    have : ((X).st j).pc ≤ 818 := by
      by_contra! far
      have := (X).past_head beforeLoad far le lt.le
      omega
    unfold Late; omega
  rcases staged v lt.le (by omega) with r|gone|⟨_,at_⟩
  · exact r
  · exact (moving v lt gone).elim
  have role : 1084 ≤ (part t).beginAt ∧ (part t).beginAt < 1853 := by
    obtain ⟨l,u⟩ := at_.resolve_left (by omega)
    cases e : part t with
    | idle => rw [e] at l; change 1853 ≤ _ at l; omega
    | schedule => rw [e] at u; change _ ≤ 807 at u; omega
    | work d =>
      rw [e] at u
      cases d with
      | loader => change _ ≤ 713 at u; omega
      | mma => change _ ≤ 1081 at u; omega
      | output => decide
  refine (before v events all sch lt.le fun j le => ?_).resolve_left (moving v lt)
  have : ((X).st j).pc ≤ 1087 := by
    by_contra! far
    have := (X).past_head firstVisit far le lt.le
    omega
  rcases lt_or_ge ((X).st j).pc 372 with early|past
  · right; unfold Late; omega
  rcases staged v (le.trans lt.le) past with r|gone|⟨_,at'⟩
  · exact .inl r
  · exact (moving v (le.trans_lt lt) gone).elim
  have := (at'.resolve_left (by omega)).1
  right; unfold Late; omega

include events all sch in
theorem opened : Grant.Opened v := by
  intro t i r row site
  have lt := (List.getElem?_eq_some_iff.mp row).1
  have six : ((v.run t).st i).pc ∈ publish := List.contains_iff_mem.mp site
  refine ⟨(published v events all sch lt six).valid ((v.run t).step row),fun next => ?_⟩
  by_contra bad
  simp only [Bool.not_eq_false] at bad
  have same := (Trace.fault_line (x := v.run t) next.le bad).1
  have soon := (publish.soon six).1
  rw [← same] at soon
  exact Bool.noConfusion ((calm v events all next.le soon).symm.trans bad)

include events all sch in
theorem handle : Handle v := fun t k live =>
  Grant.handles v (fun t k _ st j ev at_ => all (.own t k st j) (by simp [Prog.evAt,at_])) (opened v events all sch)
    (fun t j _ ev at_ => all (.own t j 0 0) (by simp [Prog.evAt,at_])) live

include events all sch in
theorem steps (live : k ≤ L) : Exited ((ℓ.prog program).env t) ((X).st k) ∨ Ready ((ℓ.prog program).env t) ((X).st k) := by
  have zero := handle v events all sch
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    exact every v all sch live (fun j lt => (ih j lt (by omega)).resolve_left (moving v (by omega)))
      (fun j le => Defined.clean v events all sch zero t (by omega)) fun _ => zero

/-- **The kernel is never undefined**: no admitted execution leaves a thread where it has no step. -/
theorem defined {ℓ : KLaunch} {a b c : Nat} (h : Host ℓ program a b c) : ¬(ℓ.prog program).Undefined := by
  rintro ⟨runs,⟨t₀,s₀,run₀,stuck₀⟩,issued,each,met,sch,E,G,events,ad⟩
  have trace (t : Thread ℓ) : Prog.Later ((ℓ.prog program).env t) ((ℓ.prog program).env t).start (issued t) ∧
      ∃ x : Trace ((ℓ.prog program).env t) (issued t), x.st 0 = ((ℓ.prog program).env t).start ∧
        (t = t₀ → (runs t).length ≤ (issued t).length ∧ Prog.NoStep ((ℓ.prog program).env t) (x.st (runs t).length)) := by
    obtain ⟨s,tail,run,eq,rest⟩ := each t
    rw [eq]
    rcases rest with rfl|⟨stuck,z,more⟩
    · by_cases same : t = t₀
      · subst same
        obtain ⟨all,x,at_,mid⟩ := through (issuedRun run₀) (tail := []) rfl
        exact ⟨⟨_,all⟩,x,at_,fun _ => ⟨by simp,mid ▸ stuck₀⟩⟩
      obtain ⟨all,x,at_,-⟩ := through (issuedRun run) (tail := []) rfl
      exact ⟨⟨_,all⟩,x,at_,fun e => (same e).elim⟩
    obtain ⟨all,x,at_,mid⟩ := through (issuedRun run) more
    exact ⟨⟨_,all⟩,x,at_,fun _ => ⟨by simp,mid ▸ stuck⟩⟩
  choose later w start stop using trace
  obtain ⟨name,index,cov⟩ := Index.full events
  have agree (t) := Scheduler.issued_broadcast h later met (t := t) (w t) (start t) events ad
  obtain ⟨v,rfl,eq⟩ := View.build h index cov.units ad met later w start (.inl ⟨_,G,events,ad⟩) agree
  obtain ⟨le,no⟩ := stop t₀ rfl
  rcases steps v events cov sch le with gone|⟨r,z,valid⟩
  · rw [eq] at gone; exact no.1 gone
  rw [eq] at valid; exact no.2 r z valid

end Lachesis.Gemm.Defined
