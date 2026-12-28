import Kernels.FA4Backward.Main.ComputeValueStage

/-! # The packed operand of dK and dV has its unique store

At this column, the packed write and its multiplication share
one odd ordinal. The even ordinals straddling it hold f32 data. -/

namespace Lachesis.Backward.Main.Tensor
open Front Setup Script Exec Issuer

set_option maxRecDepth 16000
set_option maxHeartbeats 1500000

variable {S : Launches} {D : Setup S} {H : History S} {t u : S.Thread}
  {pos : S.Thread → Nat → Nat} {b : Nat → Nat} {log : List Record}
  {i j x d r c k n g z : Nat} {a e w f : H.E} {op : AsyncOp} {l : Place}
  {p : Product t} {slot : Option Nat}

theorem packed_read (path : Load.Evidence D H pos) (hc : S.prog.Complete H.runs)
    (h : Elected D H t b) (hi : i < work D t) (hx : x < 2) (hj : j < 8)
    (lo : 256*x + 8*j ≤ d) (up : d < 256*x + 8*j + 8)
    (issued : Product.Work H t (b (site D t (kvAt D t i x j))) op e)
    (rd : H.X.Reads e) (hit : H.X.In e (some 1,.cell c r d)) :
    Factor D H pos t c r d e i x j := by
  have step : Destination D t (256*x+128) (kvAt D t i x j) := by
    rcases (show x=0 ∨ x=1 by omega) with rfl|rfl
    · exact .value hi hj
    exact .key hi hj
  obtain ⟨p,slot,kind,eq⟩ := realization step
  obtain ⟨_,_,_,act,row,part,_⟩ := station path hc h kind issued (.inl rd) hit
  rw [kind.op,eq] at act
  refine ⟨act,hi,hx,hj,row,lo,up,rd,?_⟩
  rcases part with ⟨_,lower,_⟩|⟨_,operand,_⟩
  · omega
  exact operand

end Lachesis.Backward.Main.Tensor

namespace Lachesis.Backward.Main.Compute.Logged
open Front Setup Issuer

set_option maxHeartbeats 1300000
set_option maxRecDepth 16000

variable {S : Launches} {D : Setup S} {H : History S} {C : Logged D H}
  {pos : S.Thread → Nat → Nat}

theorem packedBorder (path : Load.Evidence D H pos) (hc : S.prog.Complete H.runs)
    (placed : ∀ p, C.Placed p) : C.PackedBorder := by
  intro t b h j hj x hx p rank turn i hi col d w e issued read wr rd hw he f fr hit ni ne
  have hd : d < 2 := by unfold d; split <;> decide
  have root := Tensor.pairing h hj rank.symm
  have src := stored path hc (placed p) hd issued wr hw
  have check : (if x = .v then dvAt p.i i else dkAt D t p.i i) =
      Tensor.kvAt D t p.i d i := by
    unfold Tensor.kvAt d
    by_cases eq : x=.v <;> simp [eq]
  rw [check] at read
  have dst := Tensor.packed_read (d:=256*d+p.column/2) path hc h turn hd hi
    (by omega) (by omega) read rd he
  exact Tensor.direct path root (.put src) (.factor dst) wr rd fr hit ni ne

end Lachesis.Backward.Main.Compute.Logged
#print axioms Lachesis.Backward.Main.Compute.Logged.packedBorder
