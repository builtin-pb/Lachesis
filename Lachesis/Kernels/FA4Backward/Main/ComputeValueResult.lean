import Kernels.FA4Backward.Main.ComputeValueAckKV
import Kernels.FA4Backward.Main.ComputeValueAckQ
import Kernels.FA4Backward.Main.ComputeValueTerminal

/-! # From a commit notice to the supplying product

For a narrow tile the two feature halves are on different tensor
rows. On a wide tile the feature index is the tensor column. -/

namespace Lachesis.Backward.Main.Compute.Logged
open Front Setup Pulse Issuer

set_option maxHeartbeats 1400000
set_option maxRecDepth 16384

variable {S : Launches} {D : Setup S} {H : History S}
  {pos : S.Thread → Nat → Nat} {P : Exec.Ring.Plan Word H.E}
  {t u : S.Thread} {b : Nat → Nat} {e o : H.E} {j i m c : Nat} {v : Val} {y : Cell}

theorem query_result (path : Evidence D H pos P) (all : S.prog.Executes H.runs H.X)
    (h : Elected D H t b) (hu : Active D u) (hj : j < 2)
    (hm : m < work D t) (rank : block t+j = c) (he : y.e < 128) (hx : y.x = .q)
    (own : H.X.ev o = .own u (u,i) 0 (.issue .tcLd))
    (read : H.X.ev e = .unit o ⟨[(some 1,slot y c)],.read .weak (.feed .tmem) v⟩)
    (notice : Notice H P t (b (site D t (dqAt D t m 1 7))) u i 144 m)
    (other : Border H t (b (site D t (dqAt D t m 1 7))) (.mma 64 (128,128) false)
      u i (some 1,slot y c)) :
    FromResult (h.query all hj hm (by decide : 1 < 2) (by decide : 7 < 8)) e (slot y c) := by
  let x := h.query all hj hm (by decide : 1 < 2) (by decide : 7 < 8)
  have last : 7 < 8 := by decide
  have q : 1 < 2 := by decide
  have record : x.Recorded :=
    h.recorded all hj (dq_at h.elect hm q last) (Product.ready_dq h.active h.even q last _)
  intro w z ev
  refine Notice.load path.proto hu x record notice other own read ?_ ev
  unfold slot
  rw [ite_eq_left hx,← rank]
  exact List.mem_of_getElem? (x.query_slot y he rfl)

theorem kv_record (h : Elected D H t b) (all : S.prog.Executes H.runs H.X)
    (x : Grad) (hj : j < 2) (hm : m < work D t) (hi : i < 8) :
    (h.kv all x hj hm hi).Recorded := by
  unfold Elected.kv
  split
  · exact h.recorded all hj (dv_at h.elect hm hi)
      (Product.ready_kv h.active h.even (.inl rfl) (.inl rfl) hi _)
  exact h.recorded all hj (dk_at h.elect hm hi)
    (Product.ready_kv h.active h.even (.inr rfl) (.inr rfl) hi _)

theorem kv_result (path : Evidence D H pos P) (all : S.prog.Executes H.runs H.X)
    (h : Elected D H t b) (hu : Active D u) (hj : j < 2)
    (hm : work D t - 1 < work D t) (rank : block t+j = c) (he : y.e < 128) (hx : y.x ≠ .q)
    (own : H.X.ev o = .own u (u,i) 0 (.issue .tcLd))
    (read : H.X.ev e = .unit o ⟨[(some 1,slot y c)],.read .weak (.feed .tmem) v⟩)
    (notice : Notice H P t
      (b (site D t (if y.x = .v then dvAt (work D t-1) 7 else dkAt D t (work D t-1) 7)))
      u i (if y.x = .v then 112 else 120) 0)
    (other : Border H t
      (b (site D t (if y.x = .v then dvAt (work D t-1) 7 else dkAt D t (work D t-1) 7)))
      (.mma (if y.x = .v then 128 else 384) (256,128) false) u i (some 1,slot y c)) :
    FromResult (h.kv all y.x hj hm (by decide : 7 < 8)) e (slot y c) := by
  let last : 7 < 8 := by decide
  let x := h.kv all y.x hj hm last
  obtain ⟨tidEq,size,dst,_⟩ := h.kv_layout all y.x hj hm last
  have hit : (some 1,slot y c) ∈ outFp x.t j x.p.x := by
    have located := x.key_slot y he size dst
    have rankX : block x.t+j = c := by rw [show x.t=t from tidEq,rank]
    rw [slot,ite_eq_right hx,← rankX]
    exact List.mem_of_getElem? located
  intro w z ev
  refine Notice.load (p:=if y.x = .v then 112 else 120) (i:=0)
    path.proto hu x (kv_record h all y.x hj hm last) ?_ ?_ own read hit ev
  · by_cases sel : y.x = .v <;> simp only [x,Elected.kv,sel,↓reduceIte] at notice ⊢ <;> exact notice
  have op : x.p.x.issue = .mma (if y.x = .v then 128 else 384) (256,128) false := by
    unfold x Elected.kv
    cases y.x <;> rfl
  rw [op]
  by_cases sel : y.x = .v <;> simp only [x,Elected.kv,sel,↓reduceIte] at other ⊢ <;> exact other

end Lachesis.Backward.Main.Compute.Logged
#print axioms Lachesis.Backward.Main.Compute.Logged.query_result
#print axioms Lachesis.Backward.Main.Compute.Logged.kv_result
