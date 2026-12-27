import Kernels.SparseAttention.MemoryUse

/-! # Reading and replacing a query cell

A copy precedes the within-row reads. A read before the next row's
copy is a pipeline pair in the other direction. Two copies instead
use the first row's commit and its wait in the issuer. -/

namespace Lachesis.SparseAttention.Memory
open Front Progress

inductive Query {k : KLaunch} {d : KDecoded} (H : History k d) (c h z : Nat) : H.E → Nat → Prop
  | write {e t i w p I a} (hw : Issuer t) (hi : a < 18)
      (inside : Layout.qCol a ≤ z ∧ z < Layout.qCol a+8)
      (use : Use H c h z e t i w p I (queryPos p a) (.tcCp true) none true) : Query H c h z e (2*p)
  | read {e t i w p I a j} (hw : Issuer t) (hj : j < tiles k w) (hi : a < 18)
      (use : Use H c h z e t i w p I (scorePos (I+j) a) (.mma 400 (64,128) true)
        (some .tmem) false) : Query H c h z e (2*p+1)

namespace Query

variable {k : KLaunch} {d : KDecoded} {H : History k d} {c h z m n : Nat} {e f : H.E}

theorem here (site : Query H c h z e m) : Here H c h z e := by
  cases site with | write _ _ _ a | read _ _ _ a => exact a.toHere

theorem cover (clock : Bank.Clock H) (box : 256 ≤ z ∧ z < 400) (site : Here H c h z e)
    (issued : H.X.issueOf e ≠ none) : ∃ m, Query H c h z e m := by
  obtain ⟨_,_,_,_,_,_,_,_,_,a⟩ := site.read issued clock
  cases a.site with
  | copy hw hi inside => exact ⟨_,.write hw hi inside a⟩
  | query hw hj hi _ => exact ⟨_,.read hw hj hi a⟩
  | _ => omega

theorem alone (clock : Bank.Clock H) (left : Query H c h z e m) (right : Query H c h z f n)
    (eq : m=n) (wr : H.X.Writes e) : e = f := by
  cases left with
  | read _ _ _ a => cases a.body.writes.mp wr
  | @write _ _ _ p _ i hs hi inside a =>
    cases right with
    | read => omega
    | @write _ _ _ p' _ j ht hj inside' b =>
      obtain rfl := a.elected b hs ht
      obtain rfl : i = j := by
        unfold Layout.qCol at inside inside'; split_ifs at inside inside' <;> omega
      obtain rfl : p = p' := by omega
      exact a.alone clock b wr (b.body.writes.mpr rfl)

theorem earlier (O : Order H) (left : Query H c h z e m) (right : Query H c h z f n)
    (writes : H.X.Writes e ∨ H.X.Writes f) (lt : m < n) : H.X.Cause e f := by
  cases left with
  | @write _ _ w p I i hs hi _ a =>
    have lower := two_le_tiles k w
    cases right with
    | @write _ _ _ _ J j ht hj _ b =>
      obtain rfl := a.elected b hs ht
      have later := a.compare b
      have before := query_time (I := I) (i := i)
      have after := query_time (I := J) (i := j)
      refine a.toTensor.bridge O rfl b.toTensor a.hit b.hit rfl
        (.query hs a.visit) (.query ht b.visit) ?_
        a.route (.qDone hs) a.route (.qStart hs) ?_ ?_ ?_
      · decide
      · dsimp;omega
      · dsimp;omega
      · dsimp; unfold time at *; omega
    | @read _ _ _ _ J j u ht hu hj b =>
      obtain rfl := a.elected b hs ht
      have later := a.compare b
      have before := query_time (I := I) (i := i)
      have after := score_time (I := J+u) hj
      refine a.toTensor.flow O.clock b.toTensor a.hit b.hit
        (.query hs a.visit) (.score ht b.visit hu hj) ?_ rfl
      unfold time at *
      omega
  | @read _ _ _ _ I i v hs hv hi a =>
    cases right with
    | @write _ _ _ _ J j ht hj _ b =>
      obtain rfl := a.elected b hs ht
      have later := a.compare b
      have before := score_time (I := I+v) hi
      have after := query_time (I := J) (i := j)
      refine a.toTensor.flow O.clock b.toTensor a.hit b.hit
        (.score hs a.visit hv hi) (.query ht b.visit) ?_ rfl
      unfold time at *
      omega
    | read _ _ _ b =>
      rcases writes with h|h
      · cases a.body.writes.mp h
      · cases b.body.writes.mp h

def ranked (O : Order H) (life : Lifetime H) (box : 256 ≤ z ∧ z < 400) :
    Mma.Ranked H.X (.cell c h z) where
  uses := Query H c h z
  present {_ _} a := ⟨a.here.mem,a.here.hit,a.here.ni⟩
  cover e mem hit ni := by
    by_cases issued : H.X.issueOf e = none
    · exact .inl (life mem hit ni issued)
    · exact .inr (cover O.clock box ⟨mem,hit,ni⟩ issued)
  alone {_ _ _} a b := alone O.clock a b rfl
  earlier {_ _ _ _} a b wr lt _ := earlier O a b wr lt

end Query
end Lachesis.SparseAttention.Memory
#print axioms Lachesis.SparseAttention.Memory.Query.ranked
