import Kernels.MoeDispatch.Send.Times

/-! # Instructions of any in-bounds copy

Construct the source and pointer reads directly from their indices.
The store only occurs on the nonzero branch. -/

namespace Lachesis.Dispatch.Send.Plan
open Front
variable {S : Launches} {C : Calls} {H : History S C} {t : S.Thread}
    {P : H.Prefix t (Router.PairSupplied (S:=S) t.1)} {j r n z u d k a : Nat}
    (p : Plan P j r n z u) (hn : n ≠ 0) (hk : Owns d u k) (ha : a < 8)
include hn hk

theorem source_record :
    P.recd (p.vecStep k) = sourceRead t.1.val d z (byteAt u k) (p.a.inputs.atVec k) := by
  apply fun h => (p.walk.path.record (p.preload_mem hn h)).2.2
  simp only [preload,ite_eq_right hk.active,hk.payload]
  rcases hk.bounds with rfl|⟨rfl,more⟩
  · exact List.mem_append_left _ (.tail _ (.tail _ (.head _)))
  rw [ite_eq_right more]
  exact List.mem_append_right _ (.head _)

include ha

theorem col_mem :
    forward (S:=S) t u p.a.inputs a (p.colStep a) (p.a.ptr a) ⊆ p.records := by
  rintro ⟨i,rc⟩ h
  apply p.fan_mem hn
  rw [fan,ite_eq_right hk.active]
  exact (Loop.mem ..).mpr ⟨a,ha,h⟩

theorem dest_record : P.recd (p.colStep a) = destRead (S:=S) t d a (p.a.ptr a) := by
  rw [hk.payload]
  exact (p.walk.path.record (p.col_mem hn hk ha (List.mem_append_left _ (.head _)))).2.2

theorem store_record (go : ¬skip (p.a.ptr a)) :
    P.recd (p.storeStep k a) =
      vectorStore (S.prog.env t) ((pointer (p.a.ptr a)+byteAt u k)%2^64) (quad (p.a.inputs.atVec k)) := by
  apply fun h => (p.walk.path.record (p.col_mem hn hk ha h)).2.2
  rw [forward,ite_eq_right go]
  apply List.mem_append_right
  rcases hk.bounds with rfl|⟨rfl,more⟩
  · exact List.mem_append_left _ (.head _)
  rw [ite_eq_right more]
  exact List.mem_append_right _ (.head _)

end Lachesis.Dispatch.Send.Plan
#print axioms Lachesis.Dispatch.Send.Plan.store_record
