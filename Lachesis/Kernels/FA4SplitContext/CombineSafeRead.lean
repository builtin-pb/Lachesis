import Kernels.FA4SplitContext.CombineReader
import Kernels.FA4SplitContext.CombineCertificate

/-! # The read-side synchronization certificate for all shared intervals -/

namespace Lachesis.FA4SplitContext.Combine.Shared
open Front Flow Prepare Exec
open Dispatch (Location Record)
variable {S : Launches} {c : Call} {t : S.Thread} {p f a : Launched}
  {H : History c S p f a} {i k n off b : Nat} {z : State} {e : H.E} {v : Val}
  {P : Lane H t b z} {fp : List Location} {l : Location}

theorem Reader.safe (reader : Reader P i k fp)
    (F : Frame H) (G : Supply H) (U : H.Units) (A : Active c t b)
    (ev : H.X.ev e = .own t (t,i) k (.acc ⟨fp,.read .weak .ret v⟩)) : SafeRead H e := by
  cases reader with
  | log zero pt bytes =>
    subst k fp
    exact (log_read F G U A pt ev).2
  | index zero pt bytes =>
    subst k fp
    exact (index_value F G U A pt ev).2
  | weight zero pt late hs bytes =>
    subst k fp
    exact (read_weight F G U A pt late hs ev).2
  | vector zero pt hs low bytes =>
    subst k fp
    exact (vector_read F G U A pt hs low ev).2

theorem safe (F : Frame H) (G : Supply H) (U : H.Units) (ht : t.1.val = 2)
    (pres : H.Present t)
    (ev : H.X.ev e = .own t (t,i) k (.acc ⟨localBytes t off n,.read .weak .ret v⟩))
    (mem : H.X.In e l) : SafeRead H e := by
  obtain ⟨n',es,R⟩ := route H ht
  obtain ⟨_,⟨P⟩⟩ := R.path
  obtain ⟨j,x,hx,pos,lt,r,_,shape,_,d,hit⟩ := (R.certify F G U P).cover pres ev
  have pt : Point P i j := .inl ⟨lt,pos⟩
  rw [In,fp ev] at mem
  obtain ⟨s,_,rfl⟩ := (member ht).mp mem
  cases R with
  | active A => exact (seen ht pt hx shape hit mem).safe F G U A ev
  | pad _ _ =>
    obtain ⟨_,hs,hj⟩ := Option.bind_eq_some_iff.mp hit
    exact (Hidden.idle _ (List.mem_of_getElem? hx) shape _ _
      (List.mem_flatten.mpr ⟨_,List.mem_of_getElem? hs,List.mem_of_getElem? hj⟩) _ _ mem).elim

end Lachesis.FA4SplitContext.Combine.Shared
