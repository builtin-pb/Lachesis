import Kernels.FA4Backward.Main.ExchangeProxy
import Kernels.FA4Backward.Main.ExchangeOverlap

/-! # The copy consumes the outgoing half after the last barrier -/

namespace Lachesis.Backward.Main.Exchange
open Front Setup Exec Script
open FA4Causal (sm sm_eq)

set_option maxRecDepth 12000
set_option maxHeartbeats 1100000

variable {S : Launches} {D : Setup S} {t u : S.Thread} {H : History S}
  {pos : S.Thread → Nat → Nat} {e y o v w a q z : H.E} {i j k n m c d p r : Nat}
  {x : Ev Place} {l : Place}

variable {r' : Record} {st : List (Lachesis.Access Place Nat .unit)}
  {b : Lachesis.Access Place Nat .unit} {z' : Loc}
local notation "I" => ids S.Thread (Nat × Nat) (Nat × Nat) Place S.host

open FA4Causal (spot)
open Load
variable {g s h : Nat} {act : Act} {v' : Val} {rec : Record}

variable {rd : H.E}

theorem Move.sender (x : Move D H pos t i o rd w a)
    (path : Evidence D H pos) (hu : Active D u) (ct : block u = block t)
    (hw : 4 ≤ warp u ∧ warp u < 12) (hi : i < work D u) :
    Published D H pos u i o :=
  publish path hu hw hi x.active x.role x.turn ct x.issued
    (by simp [tcgen05,x.issued,AsyncOp.tcgen05,AsyncOp.committed]) (after_three D t i)

theorem Move.fill (x : Move D H pos t i o rd w a)
    (path : Evidence D H pos) (hit : H.X.In rd (some 1,sm c p)) :
    ∃ y, Writer D H pos i y ∧ H.X.In y (some 1,sm c p) := by
  obtain ⟨ct,lo,hi⟩ := x.source hit
  have orig : origin t (1-block t%2) = 132096 := by
    simp [origin,show 1-block t%2 ≠ block t%2 by omega]
  obtain ⟨u,k,y,z,live⟩ := present_word path x.active x.turn (g:=1-block t%2)
    (by omega) (p:=p-132096) (by omega) (e:=o) (fun u => x.sender (u:=u) path)
  rw [orig,ct,Nat.add_sub_of_le lo] at live
  exact ⟨y,.put z,live⟩

theorem sm_dom (c p k : Nat) : ∀ l ∈ sharedBytes c p k, ∃ q, l = (some 1,sm c q) := by
  intro l mem
  obtain ⟨_,_,eq⟩ := mem_sharedBytes.mp mem
  exact ⟨_,eq.symm⟩

theorem copy_page (D : Setup S) {op : Op H.E .unit}
    (own : H.X.ev o = .own t (t,n) 0 (.issue .bulkMb))
    (ev : H.X.ev y = .unit o ⟨sharedBytes c p k,op⟩)
    (hit : H.X.In y l) (obj : op.obj = false) (no : ∀ b, op.operand? ≠ some (.map b)) :
    Page H c y :=
  page_unit D own ev rfl (sm_dom c p k) hit obj no

theorem Move.source_page (x : Move D H pos t i o rd w a) (hit : H.X.In rd l) :
    Page H (block t) rd := by
  obtain ⟨_,ev⟩ := x.rd
  exact copy_page (D:=D) x.issued ev hit rfl (by simp [Op.operand?])

theorem Move.dest_page (x : Move D H pos t i o rd w a) (hit : H.X.In w l) :
    Page H (Issuer.other t) w := by
  exact copy_page (D:=D) x.issued x.cp hit rfl (by simp [Op.operand?])

theorem Move.feed (x : Move D H pos t i o rd w a)
    (z : Put D H pos u j g k y) (path : Evidence D H pos)
    (hy : H.X.In y (some 1,sm c p)) (hr : H.X.In rd (some 1,sm c p))
    (le : j ≤ i) : H.X.Cause y rd := by
  obtain ⟨ct,_⟩ := outgoing z x hy hr
  have time := x.turn.trans_eq (Life.work_eq (t:=u) (u:=t) D (by rw [ct]))
  obtain ⟨_,ev⟩ := x.rd
  have edge : H.X.IssueEdge o rd := ⟨obj_unit ev,by rw [issueOf,ev]⟩
  have lt : proxyAt D t i < Pulse.sendAt D t 344 i 2 := by
    change proxyAt D t i < (statBook D t).baseAt i + Pulse.send D t 344 i 2
    simp [proxyAt,Pulse.send]
  have paid := advertise path x.active x.role x.turn x.tx x.issued
    (by simp [tcgen05,x.issued,AsyncOp.tcgen05,AsyncOp.committed]) lt
  exact z.before path le time (by rw [ct]; exact paid) edge.base
    (by rw [ct]; exact x.source_page hr)

end Lachesis.Backward.Main.Exchange
#print axioms Lachesis.Backward.Main.Exchange.Move.fill
#print axioms Lachesis.Backward.Main.Exchange.Move.feed
