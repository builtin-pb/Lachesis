import Kernels.FA4SplitContext.CombineRoles
import Kernels.FA4SplitContext.CombineResolve
import Kernels.FA4SplitContext.CombineRingRf
import Kernels.FA4SplitContext.CombineSlice
import Kernels.FA4SplitContext.CombineExpected

/-! # Both halves of a split come from the same completed copy -/

namespace Lachesis.FA4SplitContext.Combine
open Front Flow Prepare Exec
open Dispatch (Location Record)
variable {S : Launches} {c : Call} {p f a : Launched} {t : S.Thread}
  {H : History c S p f a} {i k b off : Nat} {z : State}
  {P : Lane H t b z} {e : H.E} {v : Val}

set_option maxHeartbeats 1300000 in
theorem vector_read (F : Frame H) (G : Supply H) (U : H.Units) (A : Active c t b)
    (pt : Point P i (close (expected H t b) t c p a b (k+3)+2))
    (hk : k < (expected H t b).trips (c.count b)) (hoff : off = 0 ∨ off = 8)
    (ev : H.X.ev e = .own t (t,i) 0
      (.acc ⟨localBytes t (ring k t.2.2.val+off) 8,.read .weak .ret v⟩)) :
    v = .num (halves (expectedVector H t b k) (off / 4) % 2^64) ∧ Shared.SafeRead H e := by
  let R := expected H t b
  obtain ⟨lt,hd⟩ := trips_bound H R b
  have small := lt.trans hd
  have live := hk.trans_le lt
  obtain ⟨pc,hx⟩ := vector_entry (p:=p) (a:=a) small hk live
  have gap := close_strict R t c p a b (show k < k+3 by omega)
  have diff : close R t c p a b k-1 < close R t c p a b (k+3)+2 := by omega
  have sent := diff.trans_le (pt.through le_rfl).1
  obtain ⟨earlier,_,hr,⟨y,rfl⟩,_⟩ := pt.prior diff hx
  obtain ⟨issue,read,d,D⟩ := filled U hr (H.visible_before ev earlier hr)
  obtain ⟨j,before,wait,atWait,commits⟩ :=
    (pt.through le_rfl).four ev (scheduled small hk) D.issue
  have po := CausalPo.ordinary (H.po atWait ev (.inl before))
    (by simp [tcgen05,atWait]) (by simp [tcgen05,ev])
  have cause := fill_before D.write D.async atWait commits po.base
    (by rintro rfl; cases D.write.symm.trans ev) (proxy_own ev)
    (by rw [Exec.address,D.write,Exec.address,ev]; rfl)
  obtain ⟨hh,hi,_⟩ := decode H.contract A.request A.lo A.hi (w:=t.2.2.val/32)
    (by have := (H.combine_thread A.third).1; omega)
  obtain ⟨u,eq,_,_,left,right⟩ := G.vector A.third A.request hi hh live D.issue D.read
  have subset {l : Location} (hit : l ∈ localBytes t (ring k t.2.2.val+off) 8) : l ∈ stage t k := by
    obtain ⟨j,hj,rfl⟩ := (Shared.member A.third).mp hit
    exact (Shared.member A.third).mpr ⟨off+j,by omega,by rw [Nat.add_assoc]⟩
  have restored := D.value.trans eq
  obtain ⟨safe,readback⟩ := Shared.latest A.third ev D.writes D.not_init
    (fun l h => by rw [In,Shared.fp ev] at h; rw [In,D.footprint rfl]; exact subset h)
    (by simp [restored]) cause
    (fun _ _ hit => Shared.same_fill F G U A pt small hk sent hr D ev (subset hit))
  refine ⟨?_,safe⟩
  have half := Shared.slice8 (off:=off) A.third (by omega) ev (D.footprint rfl) restored
    (fun _ _ _ rf => readback rf)
  rw [half]
  have fit (off : Nat) : u.field off 8 < 2^64 := Nat.mod_lt _ (by decide : 0 < 256^8)
  rcases hoff with rfl|rfl
  · exact congrArg Val.num ((Nat.mod_eq_of_lt (fit 0)).symm.trans (congrArg (· % 2^64) left))
  exact congrArg Val.num ((Nat.mod_eq_of_lt (fit 8)).symm.trans (congrArg (· % 2^64) right))

end Lachesis.FA4SplitContext.Combine
