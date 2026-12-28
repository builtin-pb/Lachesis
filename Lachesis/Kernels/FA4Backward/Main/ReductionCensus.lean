import Kernels.FA4Backward.Main.ReductionPath

/-! # Reading a single update back to its unit index

No completion premise here. Even in the performed part of a stall,
the name of a writing event of a bulk instruction determines an
actual update, and the word index recovers its exact name. -/

namespace Lachesis.Backward.Main.Reduction
open Front Setup

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

variable {S : Launches} {D : Setup S} {H : History S} {t : S.Thread}
  {e o : H.E} {p a k n : Nat} {u : Told}

/-- The per-event classification required of the control path. -/
def Issued (D : Setup S) (H : History S) (e : H.E) : Prop :=
  ∃ t : S.Thread, ∃ n : Nat, ∃ x l p a k u o,
    Strip D t x l p a k ∧
    (H.runs t)[n]? = some (Reduce.bulk D t p a k u) ∧
    H.X.ev o = .own t (t,n) 0 (.issue .bulkGroup) ∧ H.X.issueOf e = some o

/-- Distinct reductions in the same thread use different arguments. -/
def Once (D : Setup S) (H : History S) : Prop :=
  ∀ ⦃t : S.Thread⦄ ⦃p a k m n : Nat⦄ ⦃u v : Told⦄, Active D t →
    (H.runs t)[m]? = some (Reduce.bulk D t p a k u) →
    (H.runs t)[n]? = some (Reduce.bulk D t p a k v) →
    H.Present t m → H.Present t n → m = n

theorem unit_position {name : H.E → Name S.Thread Place}
    (named : ∀ e, S.prog.evAt H.runs (name e) = some ((H.X.ev e).mapE name))
    (hr : (H.runs t)[n]? = some (Reduce.bulk D t p a k u))
    (own : H.X.ev o = .own t (t,n) 0 (.issue .bulkGroup))
    (unit : H.X.issueOf e = some o) (wr : H.X.Writes e) :
    ∃ j < k, name e = .unit t n 0 (j+1) ∧
      H.X.ev e = .unit o (Bulk.update (D.localBytes t a (4*k)) add
        (u.unit 0 0) (u.unit 0 (j+1)) j) := by
  obtain ⟨m,i,eq,no,hi⟩ := Prog.own_name named own
  obtain rfl : m = n := (Prod.mk.inj eq).2.symm
  obtain rfl : i = 0 := by
    cases i with
    | zero => rfl
    | succ i => simp [ownAt,hr,Reduce.bulk,Bulk.record] at hi
  obtain ⟨⟨fp,op⟩,ev⟩ := Exec.unitOf_some unit
  obtain ⟨t',n',i,j,r,b,pos,recEq,atIndex,iss,effect⟩ := Prog.unit_name named ev
  rw [no] at iss
  simp only [Name.own.injEq] at iss
  obtain ⟨rfl,rfl,_,rfl⟩ := iss
  rw [hr] at recEq
  obtain rfl := Option.some.inj recEq
  simp only [Reduce.bulk,Bulk.record,List.getElem?_cons_zero,Option.bind_some] at atIndex
  cases j with
  | zero =>
    simp only [Bulk.work,List.getElem?_cons_zero,Option.some.injEq] at atIndex
    subst b
    cases op <;> simp [Op.mapR] at effect
    simp [Exec.Writes,Exec.acc?,ev,Op.writes] at wr
  | succ j =>
    have bound := (List.getElem?_eq_some_iff.mp atIndex).1
    simp [Bulk.work] at bound
    rw [Bulk.get_update bound] at atIndex
    obtain rfl := Option.some.inj atIndex
    refine ⟨j,bound,pos,?_⟩
    cases op <;> simp [Bulk.update,Op.mapR] at effect
    obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := effect
    exact ev

end Lachesis.Backward.Main.Reduction
#print axioms Lachesis.Backward.Main.Reduction.unit_position
