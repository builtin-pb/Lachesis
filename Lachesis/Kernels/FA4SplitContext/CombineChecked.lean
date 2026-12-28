import Kernels.FA4SplitContext.CombineIndex
import Kernels.FA4SplitContext.CombineReadWeight
import Kernels.FA4SplitContext.CombineRing

/-! # A visible combine path cannot diverge from the script -/

namespace Lachesis.FA4SplitContext.Combine
open Front Flow Prepare
open Dispatch (Location Record)
variable {S : Launches} {c : Call} {p f a : Launched} {t : S.Thread}
  {H : History c S p f a} {i k b off n : Nat} {z : State}
  {P : Lane H t b z} {r : Record}

set_option maxHeartbeats 1400000 in
theorem checked (F : Frame H) (G : Supply H) (U : H.Units) (A : Active c t b)
    (P : Lane H t b z) : Checked P (trace t c p a b (expected H t b)).length := by
  let R := expected H t b
  obtain ⟨lt,hd⟩ := trips_bound H R b
  have small := lt.trans hd
  apply (loop_checked F G U A P).advance
  intro index lo hi x hx i r pt hr shape vis
  rcases tail_site small lo hx with closed|⟨j,k,idx,hk,site⟩
  · exact (closed _ _ shape).1
  cases site with
  | issue _ _ entry | commitStep _ entry | waitStep _ entry => subst x; trivial
  | weight pos entry =>
    subst x
    obtain ⟨v,rfl⟩ := shape
    obtain ⟨e,ev⟩ := vis (k:=0) (j:=0) rfl
    have val := read_weight F G U A pt (by omega) (k:=k) (by omega) ev
    rw [val.1]
    rfl
  | vector taken pos entry =>
    subst x
    obtain ⟨v,w,rfl⟩ := shape
    obtain ⟨e,ev⟩ := vis (k:=0) (j:=0) rfl
    obtain ⟨d,ed⟩ := vis (k:=0) (j:=1) rfl
    have point : Point P i (close R t c p a b (k+3)+2) := by
      rw [show close R t c p a b (k+3)+2 = index by rw [close]; omega]
      exact pt
    have left := vector_read F G U A point hk (off:=0) (.inl rfl) ev
    have right := vector_read F G U A point hk (off:=8) (.inr rfl) ed
    rw [left.1,right.1]
    rfl

#print axioms checked
end Lachesis.FA4SplitContext.Combine
