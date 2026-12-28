import Kernels.FA4SplitContext.CopyClassRecord

/-! # A slot completion has a unique unit index
The key signal follows the read and the copy. The value signal follows
one more event for the map, and both precede any zero fill. -/
namespace Lachesis.FA4SplitContext.Tile.Loader
open Front Flow Prepare Exec
open Dispatch (Location Record)
open Corr.Fix (Block shared_offset)
open Strip (indirectRec)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {t : S.Thread} {B : Block c} {R : Runner H B t}
  {i j k o idx amt n sig : Nat} {tx : Int} {raw : Val}
  {z e : H.E} {r : Record}

set_option maxHeartbeats 1200000 in
theorem Bank.Packet.named (packet : Packet t.2.1.val o amt idx r)
    (hr : (H.runs t)[i]?=some r) (ev : H.X.ev z=.own t (t,i) 0 (.issue .bulkMb))
    (sig_ : H.X.ev e=.unit z (.signal (shared t.2.1.val sig 8) (.mb n tx) raw))
    (name : H.E → Name S.Thread Location)
    (hn : ∀ a, S.prog.evAt H.runs (name a) = some ((H.X.ev a).mapE name)) :
    sig=o ∧ n=0 ∧ tx= -(amt : Int) ∧ name e=.unit t i 0 idx := by
  obtain ⟨_,p,eq,named,_⟩ := Prog.own_name hn ev
  cases eq
  obtain ⟨_,_,d,l,r',g,tag,get,hg,link,op⟩ := Prog.unit_name hn sig_
  cases named.symm.trans link
  cases get.symm.trans hr
  cases packet
  all_goals
    cases p
    swap
    · simp [tileRec,indirectRec] at hg
    have at_ : l<5 := by
      simp only [tileRec,indirectRec,List.getElem?_cons_zero,Option.bind_some] at hg
      have := (List.getElem?_eq_some_iff.mp hg).1
      split at this <;> simp at this <;> omega
    interval_cases l
    all_goals
      simp only [tileRec,indirectRec,List.getElem?_cons_zero,Option.bind_some,
        List.cons_append,List.nil_append,List.getElem?_cons_succ] at hg
      try split at hg
      all_goals simp at hg
      all_goals subst g
      all_goals simp only [Access.signal,Op.mapR,Access.mk.injEq,Op.rmw.injEq,Upd.mb.injEq,
        true_and] at op
      all_goals try contradiction
    all_goals obtain ⟨fp,⟨rfl,rfl⟩,_⟩ := op
    all_goals exact ⟨shared_offset fp,rfl,rfl,tag⟩

namespace Runner

theorem report_at (pt : R.Point i j) (hr : (H.runs t)[i]?=some r)
    (pay : Bank.Payment H t i (fullOff k) e) (hk : k<4)
    (packet : Bank.Packet t.2.1.val (fullOff o) 8192 idx r) (index : idx=2+o%2) :
    o%4=k ∧ R.Report j o e := by
  obtain ⟨z,n,tx,v,ev,s⟩ := packet.paid hr pay
  obtain ⟨name,_,_,hn,_⟩ := H.graph
  obtain ⟨eq,rfl,rfl,_⟩ := packet.named hr ev s name hn
  rw [eq] at s
  refine ⟨by unfold fullOff at eq;omega,i,z,v,pt,ev,s,?_⟩
  rw [← index]
  exact fun nm ok => (packet.named hr ev s nm ok).2.2.2

theorem query_away {u : Nat} (hr : (H.runs t)[i]?=some r)
    (pay : Bank.Payment H t i (fullOff k) e)
    (packet : Bank.Packet t.2.1.val (8*u) amt idx r) (hu : u<2) : False := by
  obtain ⟨z,n,tx,v,ev,s⟩ := packet.paid hr pay
  obtain ⟨name,_,_,hn,_⟩ := H.graph
  have eq := (packet.named hr ev s name hn).1
  unfold fullOff at eq
  omega

end Runner
end Lachesis.FA4SplitContext.Tile.Loader
#print axioms Lachesis.FA4SplitContext.Tile.Loader.Runner.report_at
