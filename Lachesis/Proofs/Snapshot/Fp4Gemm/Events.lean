import Proofs.Snapshot.Fp4Gemm.Places

/-! # From places to events and back

An event of a view belongs to a record, a record to a slot, and the slot's call says what the record holds. `Did` is a call made at a
place: a thread that came to a place made every call of its tape before it (`before`). -/
namespace Lachesis.Fp4
open Front Static Project Warp
open Flow (Term Valuation State)

variable {ℓ : KLaunch} {E : Type} {runs : Thread ℓ → List (StepOut Loc)} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {v : View ℓ runs G} {live : Thread ℓ → Nat} {wins : Thread ℓ → Bool}

namespace Tale
variable (T : Tale v live wins) {t : Thread ℓ} {m : Nat} {c : Slot} {r : StepOut Loc}
include T

/-- A record not past the one the thread stops at is a valid step of its slot. -/
theorem valid (le : m ≤ live t) (row : (runs t)[m]? = some r) :
    ∃ c : Slot, (tape t (wins t))[m]? = some c ∧ c.At ((ℓ.prog program).env t) ((v.run t).st m) ∧
      Valid ((ℓ.prog program).env t) ((v.run t).st m) r ((v.run t).st (m+1)) := by
  have lt : m < (tape t (wins t)).length := by
    by_contra! ge
    have eq : m = (tape t (wins t)).length := le_antisymm (le.trans T.inside) ge
    subst eq
    have pc := (T.ended le).1
    have none' : ((ℓ.prog program).env t).code[((v.run t).st (tape t (wins t)).length).pc]? = none := by
      rw [pc]; exact List.getElem?_eq_none le_rfl
    rcases (v.run t).step row with ok | ⟨no,_⟩
    · obtain ⟨_,_,_,site,_⟩ := stepFacts ok
      rw [none'] at site; cases site
    · exact no.1 none'
  have hc := List.getElem?_eq_getElem lt
  exact ⟨_,hc,T.at_ le hc,(T.ready le hc).valid ((v.run t).step row)⟩

/-- **What a record holds is what its place's call leaves.** -/
theorem took (le : m ≤ live t) (row : (runs t)[m]? = some r) (hc : (tape t (wins t))[m]? = some c) (op : c.op.isSome) :
    Flow.Took ((ℓ.prog program).env t) ((v.run t).st m) (callAt t c.spot (data ((v.run t).st m))) r ((v.run t).st (m+1)) := by
  obtain ⟨c',hc',at',ok⟩ := T.valid le row
  obtain rfl := Option.some.inj (hc.symm.trans hc')
  exact slot_took T.reckoned T.host hc op at' ok

/-- A record at a place without a call holds nothing. -/
theorem silent (le : m ≤ live t) (row : (runs t)[m]? = some r) (hc : (tape t (wins t))[m]? = some c) (op : c.op = none) : r = ⟨[],[]⟩ := by
  obtain ⟨c',hc',at',ok⟩ := T.valid le row
  obtain rfl := Option.some.inj (hc.symm.trans hc')
  rcases at'.steps ok with ⟨_,_,e⟩ | ⟨i,hi,_⟩
  · exact e
  · simp [Slot.call,op] at hi

/-- Below `live` a record did not fail. -/
theorem clean (lt : m < live t) : ((v.run t).st (m+1)).fault = false := by
  obtain ⟨c,hc⟩ := T.slot lt
  obtain ⟨_,_,_,ok,_⟩ := T.good t m c lt hc
  exact ok

/-- Every event with a record not past the stop is of a slot with a call. -/
theorem placed {e : E} (pos : (v.name e).record = some (t,m)) (le : m ≤ live t) :
    ∃ c r, (runs t)[m]? = some r ∧ (tape t (wins t))[m]? = some c ∧ c.op.isSome ∧
      Flow.Took ((ℓ.prog program).env t) ((v.run t).st m) (callAt t c.spot (data ((v.run t).st m))) r ((v.run t).st (m+1)) := by
  have row := List.getElem?_eq_getElem (v.index.record pos)
  obtain ⟨c,hc,_,_⟩ := T.valid le row
  by_cases op : c.op.isSome
  · exact ⟨c,_,row,hc,op,T.took le row hc op⟩
  exfalso
  have no := T.silent le row hc (by simpa using op)
  have at' := v.index.atName e
  cases n : v.name e with
  | init l => rw [n] at pos; cases pos
  | own t' m' k j =>
    rw [n] at pos at'
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj pos)
    simp [Prog.evAt,ownAt,row,no] at at'
  | unit t' m' u j =>
    rw [n] at pos at'
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj pos)
    simp [Prog.evAt,row,no] at at'

/-- Places are passed in order. -/
theorem order {m m' : Nat} {c c' : Slot} (hc : (tape t (wins t))[m]? = some c) (hc' : (tape t (wins t))[m']? = some c') :
    (c.spot < c'.spot ↔ m < m') ∧ (c.spot = c'.spot ↔ m = m') := sorted_index (tape_sorted t (wins t)) hc hc'

end Tale

/-- Thread `t` made the call of place `p` without failing: record `m`, which left `r`. -/
structure Did (T : Tale v live wins) (t : Thread ℓ) (p : Spot) (m : Nat) (r : StepOut Loc) : Prop where
  row : (runs t)[m]? = some r
  slot : ∃ c, (tape t (wins t))[m]? = some c ∧ c.op.isSome ∧ c.spot = p
  took : Flow.Took ((ℓ.prog program).env t) ((v.run t).st m) (callAt t p (data ((v.run t).st m))) r ((v.run t).st (m+1))
  clean : ((v.run t).st (m+1)).fault = false

variable {T : Tale v live wins} {t : Thread ℓ} {p : Spot} {m m' : Nat} {c : Slot} {r r' : StepOut Loc}

theorem Tale.did (T : Tale v live wins) (lt : m < live t) (hc : (tape t (wins t))[m]? = some c) (op : c.op.isSome) : ∃ r, Did T t c.spot m r :=
  have row := List.getElem?_eq_getElem (lt.trans_le (T.reach.le t))
  ⟨_,row,⟨c,hc,op,rfl⟩,T.took lt.le row hc op,T.clean lt⟩

/-- **A thread that came to a place made every call of its tape before it.** -/
theorem before (T : Tale v live wins) (le : m ≤ live t) (hc : (tape t (wins t))[m]? = some c) (made : Made t (wins t) p) (lt : p < c.spot) :
    ∃ m' r, m' < m ∧ Did T t p m' r := by
  obtain ⟨c',mem,op,rfl⟩ := made
  obtain ⟨m',hc'⟩ := List.mem_iff_getElem?.mp mem
  have lt' : m' < m := (T.order hc' hc).1.mp lt
  obtain ⟨r,did⟩ := T.did (lt'.trans_le le) hc' op
  exact ⟨m',r,lt',did⟩

namespace Did

theorem made (a : Did T t p m r) : Made t (wins t) p :=
  have ⟨c,hc,op,at_⟩ := a.slot; ⟨c,List.mem_of_getElem? hc,op,at_⟩

theorem same (a : Did T t p m r) (b : Did T t p m' r') : m = m' ∧ r = r' := by
  obtain ⟨c,hc,_,sc⟩ := a.slot; obtain ⟨c',hc',_,sc'⟩ := b.slot
  obtain rfl := (T.order hc hc').2.mp (sc.trans sc'.symm)
  exact ⟨rfl,Option.some.inj (a.row.symm.trans b.row)⟩

theorem lt {p' : Spot} (a : Did T t p m r) (b : Did T t p' m' r') (h : p < p') : m < m' := by
  obtain ⟨c,hc,_,sc⟩ := a.slot; obtain ⟨c',hc',_,sc'⟩ := b.slot
  exact (T.order hc hc').1.mp (sc ▸ sc' ▸ h)

end Did
end Lachesis.Fp4
