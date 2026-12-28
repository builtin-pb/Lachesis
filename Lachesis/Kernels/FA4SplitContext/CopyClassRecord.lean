import Kernels.FA4SplitContext.CopyClassInfo
import Kernels.FA4SplitContext.CopyClassOrigin
import Kernels.FA4SplitContext.CorrHandshake

/-! # Inverting an issued transfer
An indirect transfer has an extra read of the tensor map. The map proof
excludes a failed lookup before we count the data and completion events. -/
namespace Lachesis.FA4SplitContext.Tile.Loader
open Front Flow Prepare Exec
open Dispatch (Location Record)
open Corr.Fix (Block shared_offset)
open Strip (indirectRec direct indirect)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {t : S.Thread} {B : Block c} {R : Runner H B t}
  {i j k o idx amt pc n col row h off sig b : Nat} {x : Buffer}
  {z e : H.E} {y : Ev Location} {r : Record}

namespace Bank

inductive Packet (b o : Nat) : Nat → Nat → Record → Prop where
  | direct {src dst tail amt v w} :
      Packet b o amt 2 (tileRec src dst (shared b o 8) tail amt v w)
  | indirect {addr map src dst tail amt v y w} :
      Packet b o amt 3 (indirectRec addr map src dst (shared b o 8) tail amt v y w)

private theorem first (hr : (H.runs t)[i]?=some r) (ev : H.X.ev z=.own t (t,i) 0 y)
    (own : r.own[0]? = some [.issue .bulkMb]) : y=.issue .bulkMb := by
  obtain ⟨_,s,h,at_⟩ := H.own ev
  cases h
  cases s
  · simpa [ownAt,hr,own] using at_.symm
  simp [ownAt,hr,own] at at_

theorem Packet.issued (packet : Packet t.2.1.val o amt idx r)
    (hr : (H.runs t)[i]?=some r) (ev : H.X.ev z=.own t (t,i) 0 y) :
    y=.issue .bulkMb := by
  apply first hr ev
  cases packet <;> rfl

theorem Packet.paid (packet : Packet t.2.1.val o amt idx r)
    (hr : (H.runs t)[i]?=some r) (pay : Payment H t i (fullOff k) e) :
    ∃ z n tx v, H.X.ev z=.own t (t,i) 0 (.issue .bulkMb) ∧
      H.X.ev e=.unit z (.signal (shared t.2.1.val (fullOff k) 8) (.mb n tx) v) := by
  rcases pay with ⟨_,_,_,st⟩|⟨q,_,n,tx,v,ev,s⟩
  · cases packet.issued hr st.event
  cases packet.issued hr ev
  exact ⟨q,n,tx,v,ev,s⟩

end Bank
namespace Runner

theorem packet (pt : R.Point i j) (hr : (H.runs t)[i]?=some r)
    (hit : (body c p f t B)[j]?=some (direct pc c p.ℓ t.2.1.val x n col row h off sig)) :
    Bank.Packet t.2.1.val sig (128*Strip.rows x) 2 r := by
  obtain ⟨v,w,rfl⟩ := pt.shape (R.get hit) hr
  exact .direct

theorem mapped (U : H.Units) (pt : R.Point i j) (hr : (H.runs t)[i]?=some r)
    (ev : H.X.ev z=.own t (t,i) 0 y) (lower : 1191 ≤ pc) (upper : pc<1303)
    (hit : (body c p f t B)[j]?=some (indirect pc c p.ℓ f.ℓ t.2.1.val
      (c.k (B.b+1)) col row h off sig)) :
    Bank.Packet t.2.1.val sig 8192 3 r := by
  obtain ⟨_,_,_,⟨_,own,_⟩,_⟩ := pt.shape (R.get hit) hr
  obtain rfl := Bank.first hr ev (by rw [own];rfl)
  obtain ⟨_,_,_,_,_,rfl⟩ := indirect_record R.lane U R.ok pt (R.get hit) lower upper hr ev
  exact .indirect

theorem credit_at (pt : R.Point i j) (hr : (H.runs t)[i]?=some r)
    (pay : Bank.Payment H t i (fullOff k) e) (hk : k<4)
    (hit : (body c p f t B)[j]?=some (release pc (shared t.2.1.val (fullOff o) 8) amt)) :
    o%4=k ∧ R.Credit j o amt e := by
  obtain ⟨v,rfl⟩ := pt.shape (R.get hit) hr
  rcases pay with ⟨_,_,_,st⟩|⟨q,_,_,_,_,ev,s⟩
  · have at_ := st.single
    simp only [hr,Option.bind_some,List.getElem?_cons_zero,Option.some.injEq,List.cons.injEq,
      Ev.acc.injEq,Access.mk.injEq,Op.rmw.injEq,Upd.mb.injEq,true_and,and_true] at at_
    obtain ⟨eq,⟨rfl,rfl⟩,rfl⟩ := at_
    have same := shared_offset eq
    rw [← eq] at st
    exact ⟨by unfold fullOff at same;omega,i,v,pt,st⟩
  obtain ⟨_,_,_,_,get,busy,iss⟩ := H.issuer s
  cases iss.symm.trans ev
  cases get.symm.trans hr
  exact (busy rfl).elim

end Runner
end Lachesis.FA4SplitContext.Tile.Loader
#print axioms Lachesis.FA4SplitContext.Tile.Loader.Runner.credit_at
#print axioms Lachesis.FA4SplitContext.Tile.Loader.Runner.mapped
