import Kernels.FA4Backward.Main.ExchangeAssembled
import Kernels.FA4Backward.Main.ExchangeCopy
import Kernels.FA4Backward.Main.ComputeValueAcross

/-! # Coverage and readout of the two assembled dS halves -/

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

theorem incoming (path : Evidence D H pos) (x : DerivativeRead D H pos t i h n j e)
    (diff : j ≠ h) :
    ∃ a t' o rd w, Move D H pos t' i o rd w a ∧
      block t' = block t+h ∧ Issuer.other t' = block t+j := by
  obtain ⟨_,ack,_⟩ := assembled x path
  obtain ⟨u,o,r,w,a,z,ct⟩ := ack.receive path
  refine ⟨_,_,_,_,_,z,?_,ct⟩
  have := x.half
  have := x.peer
  have := x.who.even
  unfold Issuer.other Issuer.rank at ct
  omega

theorem transfers (path : Evidence D H pos) : Transfers D H pos := by
  refine ⟨fun {_ _ _ _ _ _} => incoming path,?_⟩
  intro t i h n j e x u hu hw ct
  have same : block u-block u%2 = block t-block t%2 := by
    have := x.half; have := x.who.even; omega
  have time := x.turn.trans_eq (Life.work_eq D same).symm
  by_cases localR : j = h
  · obtain ⟨_,ack,_⟩ := assembled x path
    obtain ⟨_,_,f,_,_,_,seen,_⟩ := (ack.advertised path).via
    exact ⟨_,seen u hu (by rw [ct,localR]) hw time⟩
  obtain ⟨_,_,_,_,_,move,src,_⟩ := incoming path x localR
  exact ⟨_,move.sender path hu (ct.trans src.symm) hw time⟩

theorem supply (path : Evidence D H pos) (x : DerivativeRead D H pos t i h n j e)
    (he : H.X.In e (some 1,sm c p)) :
    ∃ y, Writer D H pos i y ∧ H.X.In y (some 1,sm c p) := by
  obtain ⟨ct,lo,hi⟩ := operand_span x he
  have := x.who.even
  have := x.half
  have := x.peer
  have hp : p-(181248+16384*h) < 16384 := by omega
  by_cases localR : j = h
  · obtain ⟨_,ack,_⟩ := assembled x path
    obtain ⟨_,_,f,_,_,_,all,_⟩ := (ack.advertised path).via
    have same : c-c%2 = block t-block t%2 := by omega
    obtain ⟨u,hu,cu,_⟩ := Life.peer x.who.active same (by decide : 0 < 512)
    have turn := x.turn.trans_eq (Life.work_eq (t:=t) (u:=u) D (by rw [cu,same])).symm
    obtain ⟨_,_,w,y,hit⟩ := present_word (e:=f) path hu turn x.half hp
      (fun v hv cv => all v hv (by rw [cv,cu,ct]))
    rw [origin,ite_eq_left (show h = block u%2 by omega),Nat.add_sub_of_le lo,cu] at hit
    exact ⟨w,.put y,hit⟩
  obtain ⟨_,u,_,_,w,y,src,dst⟩ := incoming path x localR
  refine ⟨w,.peer y,?_⟩
  rw [In,copy_fp y.cp,dst,ct,Compute.landing,show block u%2 = h by omega]
  exact mem_sharedBytes.mpr ⟨_,hp,by rw [Nat.add_sub_of_le lo]⟩

theorem operand_page (x : DerivativeRead D H pos t i h n j e)
    (he : H.X.In e (some 1,sm c p)) : Page H (block t+j) e := by
  obtain ⟨_,_,_,own,_,_,kind,rd⟩ := x.read
  refine page_unit D own rd kind ?_ he rfl (by simp [Op.operand?])
  intro l hl
  obtain ⟨_,_,_,_,_,_,rfl⟩ := mem_sharedFp.mp hl
  exact ⟨_,by rw [x.who.active.launch]⟩

theorem local_input (path : Evidence D H pos) (x : DerivativeRead D H pos t i h n j e)
    (z : Put D H pos u m g k y) (le : m ≤ i)
    (hy : H.X.In y (some 1,sm c p)) (he : H.X.In e (some 1,sm c p)) : H.X.Cause y e := by
  obtain ⟨f,ack,via⟩ := assembled x path
  obtain ⟨ct,_⟩ := local_side z x hy he
  have time : i < work D u := x.turn.trans_eq (Life.work_eq D (by
    have := x.who.even; have := x.peer; omega))
  exact z.before path le time (by rw [ct]; exact ack.advertised path) via (by rw [ct]; exact operand_page x he)

theorem peer_input (path : Evidence D H pos) (x : DerivativeRead D H pos t i h n j e)
    (z : Move D H pos u m o rd w a) (le : m ≤ i)
    (hw : H.X.In w (some 1,sm c p)) (he : H.X.In e (some 1,sm c p)) : H.X.Cause w e := by
  obtain ⟨f,ack,via⟩ := assembled x path
  obtain ⟨ct,_⟩ := other_side z x hw he
  rw [← ct] at ack
  have live := z.dest_page hw
  have before := (ack.passed path z le live.shared).path via
  rw [ct] at live
  have later := operand_page x he
  refine .inl (before.one_proxy ?_ (live.proxy.trans later.proxy.symm)
    (.inr (live.cta.trans later.cta.symm)) (live.address.trans later.address.symm))
  rintro eq
  obtain ⟨_,_,_,_,_,_,_,ev⟩ := x.read
  rw [←eq] at ev
  have no := congrArg Lachesis.Access.op (Event.unit.inj (z.cp.symm.trans ev)).2
  cases no

end Lachesis.Backward.Main.Exchange
#print axioms Lachesis.Backward.Main.Exchange.supply
#print axioms Lachesis.Backward.Main.Exchange.transfers
#print axioms Lachesis.Backward.Main.Exchange.peer_input
