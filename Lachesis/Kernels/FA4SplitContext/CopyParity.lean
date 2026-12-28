import Kernels.FA4SplitContext.CopyTransfers
import Kernels.FA4SplitContext.CopyIndexOpen
import Kernels.FA4SplitContext.SoftEarlier

/-! # A loader entering a generation has tested both words for that slot -/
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

def Asked (R : Runner H B t) (k : Nat) (sel : Bool) (q : H.E) :=
  k < 2*Soft.size B ∧ ∃ i v, Combine.Point R.path i
      (base c p f t B.b+(Index.openAt k+sel.toNat)) ∧
    Stage H t i 1 (shared t.2.1.val (if sel then fullOff k else emptyOff k) 8)
      (Soft.Link.listen (k/4) v) q

theorem parity (k : Nat) : Phase.odd .parity (producer k) = (k/4%2 == 0) := by
  rw [producer,Soft.wake_parity,show (k/4+1+1)%2=k/4%2 by omega]

theorem earlier_test {step : Ev Location}
    (pt : Combine.Point R.path i (base c p f t B.b+j))
    (ev : H.X.ev w=.own t (t,i) s step)
    (hk : k<2*Soft.size B) (lt : Index.openAt k+sel.toNat<j) :
    ∃ q, R.Asked k sel q ∧ H.X.po q w ∧ H.X.Before q w := by
  have ne : B.b≠4294967295 := by
    have := R.lane.host
    have := H.contract.batch_le
    omega
  have bound : k/2≤Partial.high c B.b B.s-1-Partial.low c B.b B.s := by
    unfold Soft.size at hk
    omega
  obtain ⟨pc,get⟩ := Index.test_at (S.prog.env t) c p.ℓ f.ℓ t.2.1.val B.m B.h ne bound sel
  have low := Nat.add_lt_add_left lt (base c p f t B.b)
  obtain ⟨before,r,hr,⟨v,a,rfl⟩,_⟩ := pt.prior low (R.get get)
  rw [parity] at hr
  obtain ⟨q,hq⟩ := Soft.Link.earlier_stage ev (.inl before) hr (k:=1)
    (fp:=shared t.2.1.val (if sel then fullOff k else emptyOff k) 8)
    (op:=Soft.Link.listen (k/4) a) rfl
  have done : base c p f t B.b+j ≤ R.path.done.length := by unfold Combine.Point at pt;omega
  exact ⟨q,⟨hk,_,_,.inl ⟨low.trans_le done,rfl⟩,hq⟩,
    H.po hq.event ev (.inl before),Soft.Link.earlier_wait ev before hq⟩

theorem Asked.previous (got : R.Asked (k+4) sel q) :
    ∃ w, R.Asked k sel w ∧ H.X.po w q := by
  obtain ⟨bound,i,v,pt,stage⟩ := got
  obtain ⟨w,got,po,_⟩ := earlier_test pt stage.event (by omega : k<2*Soft.size B)
    (Nat.add_lt_add_right (Index.strict (show k<k+4 by omega)) sel.toNat)
  exact ⟨_,got,po⟩

end Runner
end Lachesis.FA4SplitContext.Tile.Loader
#print axioms Lachesis.FA4SplitContext.Tile.Loader.Runner.earlier_test
