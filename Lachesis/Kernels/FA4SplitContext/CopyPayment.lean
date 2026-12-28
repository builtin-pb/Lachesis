import Kernels.FA4SplitContext.CopyParity
import Kernels.FA4SplitContext.CopyClassInfo

/-! # Contributors to one full barrier

One elected arrival announces the total bytes. Each signal pays back
8192. The event name distinguishes the direct and indirect units. -/
namespace Lachesis.FA4SplitContext.Tile.Loader
open Front Flow Prepare Exec
open Dispatch (Location Record)
open Corr.Fix (Block)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {t : S.Thread} {B : Block c}
  {x u j k i d : Nat} {y : Entry Location}
open Soft.Link (Stage)
namespace Runner
variable {R : Runner H B t} {q w z : H.E} {v : Val} {a b s : Nat} {sel : Bool}

def payAt (k d : Nat) := Index.openAt k+(3+2*d)

structure Payment (R : Runner H B t) (k d : Nat) (w : H.E) : Prop where
  bound : k<2*Soft.size B
  fit : d≤Index.parts k
  at_ : if d=0 then R.Credit (payAt k d) k (8192*Index.parts k) w
    else R.Report (payAt k d) k w

theorem Payment.unique (a : R.Payment k d w) (b : R.Payment k d z) : w=z := by
  have h := a.at_
  have g := b.at_
  split_ifs at h g
  · exact h.unique g
  exact h.unique g

theorem Payment.tests (a : R.Payment k d w) (sel : Bool) :
    ∃ q, R.Asked k sel q ∧ H.X.Before q w := by
  have lt : Index.openAt k+sel.toNat < payAt k d := by unfold payAt;cases sel <;> simp <;> omega
  have hit := a.at_
  split at hit
  · obtain ⟨_,_,pt,act⟩ := hit
    obtain ⟨q,test,_,b⟩ := earlier_test pt act.event a.bound lt
    exact ⟨q,test,b⟩
  obtain ⟨_,_,_,pt,issue,ev,_⟩ := hit
  obtain ⟨q,test,_,b⟩ := earlier_test pt issue a.bound lt
  exact ⟨q,test,b.trans (.single (.inl (.inr (.inl (by rw [issueOf,ev])))))⟩

private theorem Payment.label (a : R.Payment k d w) :
    ∃ i, R.Point i (payAt k d) ∧
      (∃ y, H.X.ev w = .own t (t,i) 0 y ∨
        ∃ e op, H.X.ev e = .own t (t,i) 0 y ∧ H.X.ev w=.unit e op) := by
  have hit := a.at_
  split at hit
  · obtain ⟨i,_,pt,act⟩ := hit
    exact ⟨i,pt,_,.inl act.event⟩
  obtain ⟨i,_,_,pt,issue,ev,_⟩ := hit
  exact ⟨i,pt,_,.inr ⟨_,_,issue,ev⟩⟩

private theorem earlier (lt : k<j) (hd : d≤Index.parts k) : payAt k d < payAt j s := by
  unfold payAt
  have := Index.space lt
  omega

theorem Payment.seat (a : R.Payment k d w) (b : R.Payment j s w) : k=j ∧ d=s := by
  obtain ⟨i,p,y,act⟩ := a.label
  obtain ⟨m,q,y',act'⟩ := b.label
  have same : i=m := by
    rcases act with h|⟨_,_,h,r⟩ <;> rcases act' with g|⟨_,_,g,l⟩
    · cases h.symm.trans g; rfl
    · cases h.symm.trans l
    · cases r.symm.trans g
    cases r.symm.trans l
    cases h.symm.trans g
    rfl
  have eq : payAt k d=payAt j s := by
    have := p.order q
    have := q.order p
    omega
  rcases lt_trichotomy k j with lt|rfl|gt
  · exact (earlier lt a.fit).ne eq |>.elim
  · unfold payAt at eq
    exact ⟨rfl,by omega⟩
  exact (earlier gt b.fit).ne eq.symm |>.elim

end Runner
end Lachesis.FA4SplitContext.Tile.Loader
#print axioms Lachesis.FA4SplitContext.Tile.Loader.Runner.Payment.seat
