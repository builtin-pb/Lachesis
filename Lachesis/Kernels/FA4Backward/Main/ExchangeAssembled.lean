import Kernels.FA4Backward.Main.ExchangeNotice
import Kernels.FA4Backward.Main.ExchangeOrdinals
import Kernels.FA4Backward.Main.ExchangeOverlap

/-! # The dQ product observes both halves -/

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

theorem assembled (x : DerivativeRead D H pos t i h n j e)
    (path : Evidence D H pos) : ∃ f, Handoff D H pos (block t+j) i f ∧ H.X.BasePath f e := by
  have ht := x.who
  have base : Pulse.base (block t+j) = block t := by
    have := x.peer
    have := ht.even
    unfold Pulse.base
    omega
  obtain ⟨k,_,second,late,hit⟩ := after96 ht x.turn x.half x.term
  obtain ⟨o,op,v,own,kind,_,_,ev⟩ := x.read
  have past : H.Present t (pos t (Issuer.site D t (Issuer.dqAt D t i h n))) :=
    ⟨_,_,_,own⟩
  obtain ⟨b,_,ack,peerWait⟩ := relay path ht base x.turn past (second.trans late)
  obtain ⟨f,fence⟩ := Tensor.fence path ht.active past late hit
  have edge : H.X.IssueEdge o e := ⟨obj_unit ev,by rw [issueOf,ev]⟩
  have march := H.po fence own (.inl ((path.emb ht.active).mono late))
  have tc : H.X.tcgen05 o = true := by simp [tcgen05,own,kind]
  have peerPath := path_after fence
    (H.po peerWait fence (.inl ((path.emb ht.active).mono second))) march tc
    (by simp [allocator,tcgen05,peerWait])
  exact ⟨b,ack,peerPath.trans edge.base⟩

end Lachesis.Backward.Main.Exchange
#print axioms Lachesis.Backward.Main.Exchange.assembled
