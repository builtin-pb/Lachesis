import Kernels.FA4Backward.Main.ComputeValueReplies

/-! # Ordering across the packed-operand handoff

Any lane of a consuming warp passes the same elected lane. For
MMA-to-MMA order it suffices to choose one warp in the even CTA. -/

namespace Lachesis.Backward.Main.Tensor
open Front Setup Exec Pulse Issuer
open Compute (crossAt)

set_option maxHeartbeats 1400000
set_option maxRecDepth 16000

variable {S : Launches} {D : Setup S} {H : History S} {t u v : S.Thread}
  {pos : S.Thread → Nat → Nat} {n m k p i j x y z b d r c s g : Nat}
  {a e : H.E} {op : AsyncOp} {product : Product t} {store : Bool}

theorem elect (h : Active D t) (hw : i < 16) :
    ∃ u, Active D u ∧ block u = block t ∧ warp u = i ∧ lane u = leader D u := by
  obtain ⟨v,hv,cv,iv⟩ := Life.peer (c:=block t) h rfl (show 32*i < 512 by omega)
  obtain ⟨u,⟨same,el⟩,_⟩ := hv.leader_unique
  exact ⟨u,⟨same.1.symm.trans hv.launch⟩,same.2.1.symm.trans cv,
    same.2.2.symm.trans (by rw [warp,iv]; omega),el⟩

theorem to_packed (path : Load.Evidence D H pos) (ht : Selected D t)
    (source : Data D H pos c r d a t (site D t m) product.x.issue)
    (z : Data D H pos c r d e t n op)
    (hi : i < work D t)
    (le : m ≤ if x=0 then scoreAt i 7 else gvAt i 7)
    (late : site D t (consumeAt D t i x) ≤ n) : H.X.BaseCause a e := by
  obtain ⟨u,hu,cta,wu,el⟩ := elect ht.active (by decide : 4 < 16)
  have hw : 4 ≤ warp u ∧ warp u < 12 := by omega
  have step := hi.trans_eq (work_eq D cta.symm)
  obtain ⟨reply,lt⟩ := at_reply path ht hu hw step el
    (j:=0) cta (by decide) z.here late
  have head := stat_header path ht hu (j:=0) cta (by decide) hw step reply.sent
    (before_replied D u i x)
  exact reply.prior (product:=product) path head source z le lt

theorem transfer_to_packed (path : Load.Evidence D H pos) (ht : Selected D t)
    (source : Data D H pos c r d a v s (if store then .tcSt else .tcLd))
    (dest : Data D H pos c r d e t n op)
    (rank : block v = block t+j) (hj : j < 2)
    (hw : 4 ≤ warp v ∧ warp v < 12) (hi : i < work D v) (hx : x < 2)
    (drain : Drain D v s store b)
    (bx : b+1 < crossAt D v i x)
    (late : site D t (consumeAt D t i x) ≤ n) : H.X.BaseCause a e := by
  obtain ⟨u,⟨same,el⟩,_⟩ := source.active.leader_unique
  have hu : Active D u := ⟨same.1.symm.trans source.active.launch⟩
  have wu : 4 ≤ warp u ∧ warp u < 12 := same.2.2 ▸ hw
  have hiu := hi.trans_eq (work_eq D same.2.1)
  obtain ⟨reply,lt⟩ := at_reply path ht hu wu hiu el (same.2.1.symm.trans rank)
    hj dest.here late
  have edge := heard_reply path source.active hu hw hi same hx reply.sent
  exact reply.transfer path hu edge source dest drain (Compute.picked_first wu hiu x)
    bx (by omega) (by omega) lt

theorem read_to_packed (path : Load.Evidence D H pos) (ht : Selected D t)
    (source : Data D H pos c r d a v (readAt D v i x g) .tcLd)
    (dest : Data D H pos c r d e t n op)
    (rank : block v = block t+j) (hj : j < 2)
    (hw : 4 ≤ warp v ∧ warp v < 12) (hi : i < work D v) (hx : x < 2) (hg : g < 2)
    (late : site D t (consumeAt D t i x) ≤ n) : H.X.BaseCause a e := by
  obtain ⟨k,drain,eq⟩ := readDrain hw hi hg x
  have := read_before_cross D v i x g hg
  exact transfer_to_packed (store:=false) path ht source dest rank hj hw hi hx drain
    (by split_ifs at eq <;> omega) late

theorem store_to_packed (path : Load.Evidence D H pos) (ht : Selected D t)
    (source : Data D H pos c r d a v (writeAt D v i x g) .tcSt)
    (dest : Data D H pos c r d e t n op)
    (rank : block v = block t+j) (hj : j < 2)
    (hw : 4 ≤ warp v ∧ warp v < 12) (hi : i < work D v) (hx : x < 2) (hg : g < 2)
    (late : site D t (consumeAt D t i x) ≤ n) : H.X.BaseCause a e :=
  transfer_to_packed (store:=true) path ht source dest rank hj hw hi hx
    (storeDrain source.active hw hi hg x) (by unfold crossAt; omega) late

end Lachesis.Backward.Main.Tensor
#print axioms Lachesis.Backward.Main.Tensor.to_packed
#print axioms Lachesis.Backward.Main.Tensor.read_to_packed
#print axioms Lachesis.Backward.Main.Tensor.store_to_packed
