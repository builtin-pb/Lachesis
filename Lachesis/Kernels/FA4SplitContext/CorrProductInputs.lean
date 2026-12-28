import Kernels.FA4SplitContext.CorrProductSource
import Kernels.FA4SplitContext.CorrChainNumeric

/-! # The accumulator inputs, including the conditional inter-tile update
The model's read-from edge supplies the exact word. In particular a
bypass leaves the preceding fourth product as the next first input. -/
namespace Lachesis.FA4SplitContext.Corr.Fix.Block
open Front Flow Prepare Tile Matrix Exec
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {B : Block c} {t : S.Thread} {g : Groups H}
  {i j d u : Nat} {L : Lane H B t}

private theorem Chain.input_num (C : Chain L u g) (F : Frame H)
    (hj : j<Soft.size B) (hi : i<4) (add : 0<j+i) :
    ∃ m, H.X.rv (g.pv j i).acc=.num m := by
  have first := (Soft.extent B H.contract).1
  exact (C.records.runningValue j hj i hi add).number F C.life
    (C.records.value 0 first 0 (by decide)) (C.records.value j hj i hi)
    (C.records.valueOrder _ first _ (by decide) j hj i hi (by omega))

theorem Chain.later (C : Chain L u g) (F : Frame H) (hd : d<128)
    (hj : j<Soft.size B) (i : Nat) (hi : i<3) :
    ∃ m, H.X.rv (g.pv j (i+1)).acc=.num m ∧
      bits m (32*(128*(t.2.2.val%128)+d)) 32 =
      bits (g.pv j i).packed (32*(128*(t.2.2.val%128)+d)) 32 := by
  have hi' : i+1<4 := by omega
  have add : 0<j+(i+1) := by omega
  obtain ⟨m,val⟩ := C.input_num F hj hi' add
  have first := C.records.value _ hj i (by omega)
  have acc := C.records.runningValue _ hj _ hi' add
  have src := AtCell.next (.product (i:=i) hj (by omega)) (.input hj hi' add)
    C hd (by omega)
  exact ⟨m,val,acc.bits_eq first (by omega) hd src val⟩

theorem Chain.advance (C : Chain L u g) (F : Frame H) (hd : d<128)
    (hj : j+1<Soft.size B) :
    let Y := factors H B t (turns c B.b B.s-(j+1)) u
    let o := bits (g.pv j 3).packed (32*(128*(t.2.2.val%128)+d)) 32
    (Y.mask u ≠ 0 → Y.previous (d/16) (d%16)=o) ∧
      ∃ m, H.X.rv (g.pv (j+1) 0).acc=.num m ∧
        bits m (32*(128*(t.2.2.val%128)+d)) 32 = adjusted H B t j u d o := by
  dsimp only
  have bound : j<turns c B.b B.s := by change j<Soft.size B-1; omega
  have earlier : j<Soft.size B := by omega
  have first := C.records.value j earlier 3 (by decide)
  have acc := C.records.runningValue _ hj 0 (by decide) (by omega)
  obtain ⟨m,val⟩ := C.input_num F hj (i:=0) (by decide) (by omega)
  unfold adjusted
  split
  · rename_i skip
    refine ⟨fun bad => (bad skip).elim,m,val,?_⟩
    exact acc.bits_eq first (by omega) hd (C.bypass hd hj (fun h => h skip)) val
  rename_i run
  obtain ⟨r,w,read,write⟩ := L.transfers C.half hd bound run
  have load := AtCell.next (.product earlier (i:=3) (by decide)) (.lane read)
    C hd (by omega)
  have save := AtCell.next (.lane write) (.input hj (i:=0) (by decide) (by omega))
    C hd (by omega)
  unfold Accumulated at acc
  rw [val] at acc
  refine ⟨fun _ => ?_,m,val,?_⟩
  · cases read with
    | load _ _ _ _ unit =>
      exact from_rectangle unit first.stored (by omega) hd load
    | last _ _ _ => omega
  cases write with
  | store _ _ _ _ unit =>
    exact into_rectangle acc unit (by omega) hd (L.fits C.half hd bound run) save

theorem Chain.finish (C : Chain L u g) (hd : d<128) :
    (finals H B t u).accum (d/8) (d%8) =
      bits (g.pv (Soft.size B-1) 3).packed (32*(128*(t.2.2.val%128)+d)) 32 := by
  have pos := (Soft.extent B H.contract).1
  have hj : turns c B.b B.s < Soft.size B := by change Soft.size B-1 < Soft.size B;omega
  obtain ⟨r,T⟩ := L.last C.half hd
  have load := AtCell.next (.product hj (i:=3) (by decide)) (.lane T) C hd (by omega)
  cases T with
  | load bad _ _ _ _ => omega
  | last _ _ unit =>
    exact from_rectangle unit (C.records.value _ hj 3 (by decide)).stored (by omega) hd load

end Lachesis.FA4SplitContext.Corr.Fix.Block
#print axioms Lachesis.FA4SplitContext.Corr.Fix.Block.Chain.advance
#print axioms Lachesis.FA4SplitContext.Corr.Fix.Block.Chain.finish
