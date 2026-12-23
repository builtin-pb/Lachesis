import Proofs.Snapshot.Fp4Gemm.Defined

/-! # No launch is undefined -/
namespace Lachesis.Fp4
open Front Static Project Warp
open Flow (Term Valuation State)

variable {ℓ : KLaunch} {E : Type} {runs : Thread ℓ → List (StepOut Loc)} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {v : View ℓ runs G} {live : Thread ℓ → Nat} {wins : Thread ℓ → Bool}

/-- The loads of Tensor Memory's address return 0. -/
def Zero (v : View ℓ runs G) (live : Thread ℓ → Nat) (wins : Thread ℓ → Bool) : Prop :=
  ∀ t m (c : Slot), m < live t → (tape t (wins t))[m]? = some c → c.op.isSome → c.spot.pc ∈ handles →
    (∀ m' < m, ∀ a : Slot, (tape t (wins t))[m']? = some a → a.Good (v.run t) m') →
    ∀ d, d ∈ [345,593] → (∃ w sp k a, c.call ((v.run t).st m) = some (.ld w sp k [d] a)) → ((v.run t).st (m+1)).regs d = some 0

/-- What is known of a view in which every record is its slot's. -/
structure Tale (v : View ℓ runs G) (live : Thread ℓ → Nat) (wins : Thread ℓ → Bool) : Prop where
  host : Host ℓ
  reckoned : Reckoned
  reach : Reach v live
  won : Elections ℓ program runs wins
  picks : Picks wins
  good : ∀ t m (c : Slot), m < live t → (tape t (wins t))[m]? = some c → c.Good (v.run t) m

theorem Reach.tale (R : Reach v live) (n : Reckoned) (h : Host ℓ) (won : Elections ℓ program runs wins) (pk : Picks wins)
    (zero : Zero v live wins) : Tale v live wins := ⟨h,n,R,won,pk,R.good n h won (steps_all n h) (fetches_all v n h) zero⟩

namespace Tale
variable (T : Tale v live wins) {t : Thread ℓ} {m : Nat} {c : Slot}
include T

theorem prior (le : m ≤ live t) : ∀ m' < m, ∀ a : Slot, (tape t (wins t))[m']? = some a → a.Good (v.run t) m' :=
  fun m' lt a ha => T.good t m' a (lt.trans_le le) ha

theorem at_ (le : m ≤ live t) (hc : (tape t (wins t))[m]? = some c) : c.At ((ℓ.prog program).env t) ((v.run t).st m) :=
  at_slot T.host v t (wins t) hc (T.prior le)

theorem holds (le : m ≤ live t) (inside : m ≤ (tape t (wins t)).length) : Holds' (tape t (wins t)) m ((v.run t).st m) :=
  Fp4.holds T.reckoned T.host (v.run t) (v.start t) (fun _ _ hc prior => at_slot T.host v t (wins t) hc prior) inside (T.prior le)

/-- A thread that has passed its tape has exited. -/
theorem ended (le : (tape t (wins t)).length ≤ live t) :
    ((v.run t).st (tape t (wins t)).length).pc = program.body.length ∧ ((v.run t).st (tape t (wins t)).length).fault = false := by
  have := (follows T.host v t (wins t)).2 fun m a ha => by
    simpa using T.prior le m (List.getElem?_eq_some_iff.mp ha).1 a ha
  simpa using this

/-- No record lies past the tape. -/
theorem inside : live t ≤ (tape t (wins t)).length := by
  by_contra! lt
  exact Nat.lt_irrefl _ (Told.inside (T.prior lt.le) T.host (lt.trans_le (T.reach.le t)))

theorem slot (lt : m < live t) : ∃ c : Slot, (tape t (wins t))[m]? = some c := ⟨_,List.getElem?_eq_getElem (lt.trans_le T.inside)⟩

theorem eligible (le : m ≤ live t) : Eligible ((v.run t).st m) := by
  induction m with
  | zero => rw [v.start]; exact ⟨0,by decide,.inl rfl⟩
  | succ m ih =>
    obtain ⟨c,hc⟩ := T.slot (t := t) (m := m) (by omega)
    obtain ⟨r,row,valid,ok,_⟩ := T.good t m c (by omega) hc
    obtain ⟨z,hz,e⟩ := ih (by omega)
    obtain ⟨_,g,i,site,f⟩ := stepFacts valid
    by_cases el : isElect i
    · cases i <;> first | (cases el; done) | skip
      rename_i d p mask
      by_cases fire : g.eval ((ℓ.prog program).env t) ((v.run t).st m) = some true
      · obtain ⟨ch,step⟩ := Flow.took site fire (T.at_ (by omega) hc).2.1 valid
        obtain ⟨y,hy,e',_⟩ := T.won row site step ok
        exact ⟨y,hy,.inr e'⟩
      · exact ⟨z,hz,by rw [f.elected ok (.inl fire)]; exact e⟩
    · exact ⟨z,hz,by rw [f.elected ok (.inr (by simpa using el))]; exact e⟩

/-- At a slot the thread has a step. -/
theorem ready (le : m ≤ live t) (hc : (tape t (wins t))[m]? = some c) : Project.Ready ((ℓ.prog program).env t) ((v.run t).st m) := by
  have at' := T.at_ le hc
  have hold := T.holds le (List.getElem?_eq_some_iff.mp hc).1.le
  obtain ⟨_,_,body⟩ := id at'
  cases op : c.op with
  | none => simp only [op] at body; exact body.1
  | some j =>
    simp only [op] at body
    obtain ⟨_,i,_,hi,stepsOf⟩ := body
    have table := (tape_call T.reckoned T.host (List.mem_of_getElem? hc)).resolve_left (by simp [op]) ((v.run t).st m)
    have call : c.call ((v.run t).st m) = some i := by simp [Slot.call,op,hi]
    obtain rfl := Option.some.inj (call.symm.trans table)
    obtain ⟨ch,r,z,step⟩ := steps_all T.reckoned T.host hc (by simp [op]) (T.eligible le) hold
    exact ⟨r,z,(stepsOf r z).mpr ⟨ch,step⟩⟩

end Tale

/-- **No launch is undefined**, once the loads of the address return 0. -/
theorem defined_of (n : Reckoned) (h : Host ℓ)
    (zero : ∀ {runs : Thread ℓ → List (StepOut Loc)} {E : Type} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E} (v : View ℓ runs G) (live wins),
      Total (ℓ.prog program) runs v.name → Reach v live → Elections ℓ program runs wins → Zero v live wins) : ¬(ℓ.prog program).Undefined := by
  rintro ⟨runs,⟨t₀,s₀,run₀,stuck₀⟩,issued,each,met,sch,E,G,events,ad⟩
  have trace (t : Thread ℓ) : Prog.Later ((ℓ.prog program).env t) ((ℓ.prog program).env t).start (issued t) ∧
      ∃ x : Trace ((ℓ.prog program).env t) (issued t), x.st 0 = ((ℓ.prog program).env t).start ∧
        (t = t₀ → (runs t).length ≤ (issued t).length ∧ Prog.NoStep ((ℓ.prog program).env t) (x.st (runs t).length)) := by
    obtain ⟨s,tail,run,eq,rest⟩ := each t
    rw [eq]
    rcases rest with rfl|⟨stuck,z,more⟩
    · by_cases same : t = t₀
      · subst same
        obtain ⟨all,x,at_,mid⟩ := Project.Defined.through (Project.Defined.issuedRun run₀) (tail := []) rfl
        exact ⟨⟨_,all⟩,x,at_,fun _ => ⟨by simp,mid ▸ stuck₀⟩⟩
      obtain ⟨all,x,at_,-⟩ := Project.Defined.through (Project.Defined.issuedRun run) (tail := []) rfl
      exact ⟨⟨_,all⟩,x,at_,fun e => (same e).elim⟩
    obtain ⟨all,x,at_,mid⟩ := Project.Defined.through (Project.Defined.issuedRun run) more
    exact ⟨⟨_,all⟩,x,at_,fun _ => ⟨by simp,mid ▸ stuck⟩⟩
  choose later w start stop using trace
  obtain ⟨v,all,rfl,wins,won,pk⟩ := View.of h events ad met later w start
  have T := (Reach.full v h events all).tale n h won pk (zero v _ wins all (Reach.full v h events all) won)
  obtain ⟨le,no⟩ := stop t₀ rfl
  rcases lt_or_ge (runs t₀).length (tape t₀ (wins t₀)).length with lt | ge
  · obtain ⟨r,z,valid⟩ := T.ready le (List.getElem?_eq_getElem lt)
    exact no.2 r z valid
  · have eq : (runs t₀).length = (tape t₀ (wins t₀)).length := le_antisymm (le.trans T.inside) ge
    have := (T.ended (eq ▸ le)).1
    rw [eq] at no
    exact no.1 (by unfold Exited; rw [this]; exact List.getElem?_eq_none le_rfl)

end Lachesis.Fp4
