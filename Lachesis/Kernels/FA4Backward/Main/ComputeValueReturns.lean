import Kernels.FA4Backward.Main.ComputeValueStation
import Kernels.FA4Backward.Main.ComputeValueSurround
import Kernels.FA4Backward.Main.ComputeValueReceived

/-! # The final product of a run feeds its consumer

The observing lane may be in either rank. Every matching lane
in the consumer warp has the ordinal of that final product. -/

namespace Lachesis.Backward.Main.Tensor
open Front Setup Script Exec Issuer

set_option maxRecDepth 16000
set_option maxHeartbeats 1500000

variable {S : Launches} {D : Setup S} {H : History S} {t u : S.Thread}
  {pos : S.Thread → Nat → Nat} {b : Nat → Nat} {log : List Record}
  {i j x d r c k n g z : Nat} {a e w f : H.E} {op : AsyncOp} {l : Place}
  {p : Product t} {slot : Option Nat}

theorem receives {g : Nat → Nat}
    (path : Load.Evidence D H pos) (hc : S.prog.Complete H.runs)
    (h : Elected D H t b) (step : Destination D t z k) (hu : Active D u)
    (index : (schedule (actions D) (finish D) u).Positions u 0 (H.runs u) (actions D u) log g)
    (get : ∀ e, Data D H pos c r d e u n .tcLd → H.X.Reads e →
      Item D H pos t c r d e (2*k)) :
    Border H t (b (site D t k)) op u (g n) (some 1,.cell c r d) := by
  intro w e issued read wr rd hw he f fr hit ni not_old
  obtain ⟨mat,root⟩ := ordinary_mma path hc h step issued (.inr wr) hw (.inr wr)
  have fetch := from_work path hc hu index read (.inl rd) he
  refine direct path root (.matrix mat) (get e fetch rd) wr rd fr hit ni ?_
  rintro rfl
  exact not_old (known_op h step issued).2

theorem query_return {g : Nat → Nat}
    (path : Load.Evidence D H pos) (hc : S.prog.Complete H.runs)
    (h : Elected D H t b) (root : Pairing D t c) (hu : Active D u)
    (index : (schedule (actions D) (finish D) u).Positions u 0 (H.runs u) (actions D u) log g)
    (hw : warp u < 4) (owner : block u = c) (hm : i < work D t) :
    Border H t (b (site D t (dqAt D t i 1 7))) (.mma 64 (128,128) false) u
      (g ((prologue D u ++ [firstAction u]).length+3+i*Reduce.stride D u+2+x%64/32))
      (some 1,.cell c (r%128) (64+x%64)) := by
  rw [← Reduce.page]
  apply receives path hc h (.query (q:=1) (i:=7) hm (by decide) (by decide)) hu index
  intro e data rd
  exact .query (u:=u) (i:=i) (g:=x%64/32)
    ⟨data,hw,by rwa [root.turn owner],by omega,owner,by omega,by omega,by omega,rd⟩

theorem kv_return {g : Nat → Nat}
    (path : Load.Evidence D H pos) (hc : S.prog.Complete H.runs)
    (h : Elected D H t b) (hu : Active D u)
    (index : (schedule (actions D) (finish D) u).Positions u 0 (H.runs u) (actions D u) log g)
    (hw : 4 ≤ warp u ∧ warp u < 12) (owner : block u = c)
    (w : Grad) (hx : x < 128) :
    Border H t (b (site D t (lastFinal D t w))) (.mma (if w=.v then 128 else 384) (256,128) false) u
      (g ((Load.statBook D u).baseAt (work D u)+Final.atBurst D u w (x%64/32)))
      (some 1,.cell c (r%128) ((if w=.v then 128 else 384)+x)) := by
  have step := final_intro h.active w
  apply receives path hc h step hu index
  intro e data rd
  exact .burst (u:=u) (w:=w) (g:=x%64/32) ⟨data,hw,owner,by omega,by omega,by omega,rd⟩

end Lachesis.Backward.Main.Tensor
#print axioms Lachesis.Backward.Main.Tensor.query_return
#print axioms Lachesis.Backward.Main.Tensor.kv_return
