import Kernels.FA4Backward.Main.ComputeValueNamedEnds
import Kernels.FA4Backward.Main.ComputeValueRole
import Kernels.FA4Backward.Main.ComputeValueLabel

/-! # Census of all tensor accesses, including truncated executions -/

namespace Lachesis.Backward.Main.Tensor
open Front Setup Script Exec

set_option maxRecDepth 16000
set_option maxHeartbeats 1400000

variable {S : Launches} {D : Setup S} {H : History S} {e : H.E} {t : S.Thread}
  {p : Product t} {c r d i n k m : Nat} {slot : Option Nat} {pos : S.Thread → Nat → Nat}
  {a : Act} {q : Record} {op : AsyncOp}

structure Data (D : Setup S) (H : History S) (pos : S.Thread → Nat → Nat)
    (c r d : Nat) (e : H.E) (t : S.Thread) (i : Nat) (op : AsyncOp) : Prop where
  active : Active D t
  label : Label D H pos e t c r d i op
  work : Product.Work H t (pos t i) op e
  payload : Payload H e
  whole : Whole H e
  touch : Touch H e (some 1,.cell c r d)

theorem positioned (h : Active D t) (loc : Location D t i a)
    (hr : (H.runs t)[pos t i]? = some q) (hs : shape t a m q)
    (atI : AtIssue H t (pos t i) e) (visit : Visit H e (some 1,.cell c r d)) :
    ∃ op, Data D H pos c r d e t i op := by
  cases loc with
  | @mma k p hw even el hit =>
    obtain ⟨y,s,kind⟩ := issued h el hit
    obtain ⟨ready,pack,atK⟩ := kind.facts h even el
    rw [Option.some.inj (hit.symm.trans atK)] at hs
    obtain ⟨⟨_,_,rfl⟩,_⟩ := hs
    obtain ⟨hwk,payload,whole,touch,rank,row,what⟩ := mma h hr atI visit ready.layout pack
    exact ⟨_,h,.multiply hw even el kind hr rank row what,hwk,payload,whole,touch⟩
  | store hw hi hx hg =>
    obtain ⟨⟨_,_,rfl⟩,_⟩ := hs
    obtain ⟨hwk,owner,row,lo,up,wr,payload,whole,touch⟩ := store D hr atI visit.2.2
    exact ⟨_,h,.store hw hi hx hg owner row lo up wr hr,hwk,payload,whole,touch⟩
  | read hw hi hx hg =>
    obtain ⟨⟨_,rfl⟩,_⟩ := hs
    obtain ⟨hwk,owner,row,lo,up,rd,payload,whole,touch⟩ := load D hr atI visit.2.2
    exact ⟨_,h,.read hw hi hx hg owner row lo up rd,hwk,payload,whole,touch⟩
  | final hw hx hs' =>
    obtain ⟨⟨_,rfl⟩,_⟩ := hs
    obtain ⟨hwk,owner,row,lo,up,rd,payload,whole,touch⟩ := load D hr atI visit.2.2
    exact ⟨_,h,.final hw hx hs' owner row lo up rd,hwk,payload,whole,touch⟩
  | query hw hi hk =>
    obtain ⟨⟨_,rfl⟩,_⟩ := hs
    obtain ⟨hwk,owner,row,lo,up,rd,payload,whole,touch⟩ := load D hr atI visit.2.2
    exact ⟨_,h,.query hw hi hk owner row lo up rd,hwk,payload,whole,touch⟩

def Census (D : Setup S) (H : History S) (pos : S.Thread → Nat → Nat) :=
  ∀ ⦃e c r d⦄, Visit H e (some 1,.cell c r d) →
    (GrantCells D H pos c e ∧ Single D H pos Forward.atTake (c/2*2) 3 0 e) ∨
    (∃ t i op, Data D H pos c r d e t i op) ∨
    (FreeCells D H pos c e ∧ Single D H pos Forward.atFree c 2 1 e)

theorem census
    (emb : ∀ t, Active D t →
      (schedule (actions D) (finish D) t).Embedding H t (actions D t) (pos t)) :
    Census D H pos := by
  intro e c r d visit
  obtain ⟨t,h,i,a,m,q,entry,hr,hs,atI,tag⟩ := Traffic.cell emb visit.1 visit.2.2
  rcases tag with rfl|rfl|go
  · exact .inl (allocation h entry hr hs atI visit.2.2)
  · exact .inr (.inr (deallocation h entry hr hs atI visit.2.2))
  have trig : Trigger q := by
    rcases go with ⟨p,rfl⟩|⟨_,_,rfl⟩|⟨_,_,rfl⟩
    · obtain ⟨⟨_,_,rfl⟩,_⟩ := hs
      exact ⟨p.x.issue,rfl,rfl,nofun⟩
    · obtain ⟨⟨_,rfl⟩,_⟩ := hs
      exact ⟨.tcLd,rfl,rfl,nofun⟩
    obtain ⟨⟨_,_,rfl⟩,_⟩ := hs
    exact ⟨.tcSt,rfl,rfl,nofun⟩
  exact .inr (.inl ⟨t,i,positioned h (Search.locate entry hs trig) hr hs atI visit⟩)

end Lachesis.Backward.Main.Tensor
#print axioms Lachesis.Backward.Main.Tensor.census
