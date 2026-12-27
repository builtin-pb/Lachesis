import Kernels.MoeDispatch.Send.Times

/-! # Instructions of any in-bounds copy

Construct the source and pointer reads directly from their indices.
The store only occurs on the nonzero branch. -/

namespace Lachesis.Dispatch.Send.Plan
open Front
variable {S : Launches} {C : Calls} {H : History S C} {t : S.Thread}
    {P : H.Prefix t (fun _ => True)} {j r n z u d k a : Nat}
    (p : Plan P j r n z u) (hn : n ≠ 0) (hd : d < 4) (hk : k < iters d u) (ha : a < 8)
include hn hd hk

theorem vec_mem : (p.a.bundle d k).records (S:=S) t d z u k (p.vecStep d k) ⊆ p.records := by
  rintro ⟨i,rc⟩ h
  apply p.bundle_mem hn
  apply (Loop.mem ..).mpr
  refine ⟨d,hd,List.mem_append_right _ ?_⟩
  exact (Loop.mem ..).mpr ⟨k,hk,h⟩

theorem source_record :
    P.recd (p.vecStep d k+2) = sourceRead t.1.val d z (byteAt u k) (p.input d k) :=
  (p.walk.path.record (p.vec_mem hn hd hk (List.mem_append_left _ (.head _)))).2.2

include ha
theorem col_mem :
    forward (S:=S) t d a (p.colStep d k a) (byteAt u k) (p.input d k) (p.ptr d k a) ⊆ p.records := by
  rintro ⟨i,rc⟩ h
  apply p.vec_mem hn hd hk
  apply List.mem_append_right
  exact (Loop.mem ..).mpr ⟨a,ha,h⟩

theorem dest_record : P.recd (p.colStep d k a) = destRead (S:=S) t d a (p.ptr d k a) :=
  (p.walk.path.record (p.col_mem hn hd hk ha (List.mem_append_left _ (.head _)))).2.2

theorem store_record (go : ¬skip (p.ptr d k a)) :
    P.recd (p.colStep d k a+4) =
      vectorStore (S.prog.env t) ((pointer (p.ptr d k a)+byteAt u k)%2^64) (quad (p.input d k)) := by
  apply fun h => (p.walk.path.record (p.col_mem hn hd hk ha h)).2.2
  rw [forward,ite_eq_right go]
  exact List.mem_append_right _ (.head _)

end Lachesis.Dispatch.Send.Plan
#print axioms Lachesis.Dispatch.Send.Plan.store_record
