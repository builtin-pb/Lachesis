import Kernels.FA4SplitContext.CorrCertified
import Kernels.FA4SplitContext.SoftRecord
import Kernels.FA4SplitContext.W15Safe

/-! # Checking a particular stopped run

The certificate for a lane chooses an end state. The stalled run supplies
its own. The runs have the same issued records. Where every script action
emits a record, the two paths agree on which action a record belongs to,
even at the first unexpected reply. -/

namespace Lachesis.FA4SplitContext
open Front Flow Prepare
open Dispatch (Location)
variable {c : Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {H : History c S p f a} {σ : Stall c S p f a} {z : State}
  {es : List (Entry Location)} {n m i j k : Nat}

private theorem pointRank_le {y : State} {P : Combine.Path H t es z n}
    {Q : Combine.Path H t es y m} (active : ∀ x ∈ es, x.Active)
    (left : Combine.Point P i j) (right : Combine.Point Q i k) : j ≤ k := by
  induction j generalizing i k with
  | zero => exact Nat.zero_le _
  | succ j ih =>
    have lt : j < P.done.length := by unfold Combine.Point at left; omega
    have first := List.getElem?_eq_getElem (show j < es.length by
      rw [P.script_eq,List.length_append]; omega)
    obtain ⟨small,r,hr,shape,_⟩ := left.prior (Nat.lt_succ_self j) first
    obtain ⟨l,_,next,_⟩ := Combine.at_point Q (small.le.trans right.upper) hr
      (active _ (List.mem_of_getElem? first) shape)
    have earlier : Combine.Point P (P.along.pos j) j := .inl ⟨lt,rfl⟩
    exact (ih earlier next).trans_lt ((next.order right).mp small)

theorem Corr.Fix.FitsRun.exact_path (cert : Corr.Fix.FitsRun H t es n)
    (pres : H.Present t) (active : ∀ x ∈ es, x.Active)
    (P : Combine.Path H t es z n) : W15.Exact P := by
  obtain ⟨y,Q,checked⟩ := cert
  intro _
  by_contra bad
  obtain ⟨x,r,hx,hr,shape,wrong⟩ := P.cut bad
  have seen : Q.pre[P.pre.length]? = some r := by
    simpa only [Q.steps_eq,checked.clear pres,List.append_nil] using hr
  obtain ⟨j,action,get,at_⟩ := Q.along.cover seen (active _ (List.mem_of_getElem? hx) shape)
  have left : Combine.Point P P.pre.length P.done.length := .inr ⟨rfl,rfl⟩
  have right : Combine.Point Q P.pre.length j :=
    .inl ⟨(List.getElem?_eq_some_iff.mp get).1,at_.symm⟩
  have eq := le_antisymm (pointRank_le active left right) (pointRank_le active right left)
  rw [eq,Q.script_eq,List.getElem?_append_left (List.getElem?_eq_some_iff.mp get).1] at hx
  cases Option.some.inj (get.symm.trans hx)
  obtain ⟨_,hr',_,ok⟩ := Q.along.visit get
  rw [at_] at hr'
  cases Option.some.inj (hr'.symm.trans seen)
  exact wrong ok

theorem Stall.stop_of_path (pres : σ.H.Present t)
    (stuck : ∀ r y, ¬Valid (S.prog.env t) z r y)
    {P : Combine.Path σ.H t es z n} (ok : W15.Exact P) (last_ : Tile.leave ∈ es) :
    σ.Finished t := by
  rcases (ok.checked.issued pres).2.2 with ⟨r,y,v⟩|⟨_,ex⟩
  · exact (stuck r y v).elim
  exact ok.exit pres last_ ex

end Lachesis.FA4SplitContext

#print axioms Lachesis.FA4SplitContext.Corr.Fix.FitsRun.exact_path
#print axioms Lachesis.FA4SplitContext.Stall.stop_of_path
