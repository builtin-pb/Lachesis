import Kernels.FA4SplitContext.FBring
import Kernels.FA4SplitContext.FBcast

/-! # Thread state entering forward's first role test -/
namespace Lachesis.FA4SplitContext.Tile.Seed
open Front Flow Prepare
open Dispatch (Location Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {H : History c S p f a} {i k : Nat} {y : Ev Location}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem boot (F : Frame H) (ht : t.1.val = 1) {d : H.E}
    (ev : H.X.ev d = .own t (t,i) k y) (use : ∀ r, (H.runs t)[i]? = some r → ¬ Quiet r) :
    AtStep H t i 33 31 3 (baseRegs c t.2.2.val t.2.1.val (t.2.2.val/32)) := by
  have lim := (limits H ht).2
  have a25 := fetch H ht ev use
  have a26 := alu H ev use ht (v:=1024) a25 rfl rfl rfl rfl rfl rfl
  have a27 := broadcast H ht ev use (val:=1024) F a26 rfl rfl rfl (by decide) (by decide) rfl rfl
  have a28 := alu H ev use ht (v:=t.2.2.val) a27 rfl rfl rfl rfl rfl rfl
  have e : AluOp.apply (.shr 32 false) [t.2.2.val,5] = t.2.2.val/32 := by
    rw [a_shr,Nat.mod_eq_of_lt (by omega),Nat.shiftRight_eq_div_pow]
    rfl
  have a29 := alu H ev use ht a28 rfl rfl rfl rfl rfl e
  have a30 := broadcast H ht ev use (val:=t.2.2.val/32) F a29 rfl rfl rfl (by omega) (by decide) rfl rfl
  have a31 := broadcast H ht ev use (val:=t.2.2.val/32) F a30 rfl rfl rfl (by omega) (by decide) rfl rfl
  obtain ⟨s,z,hs,le,go⟩ := a31
  refine ⟨s,z,⟨hs.pc,hs.mt,fun x v hx => hs.kn (Keeps.lookup ?_ hx),trivial⟩,le,go⟩
  repeat' first | exact True.intro | refine And.intro rfl ?_

#print axioms boot
end Lachesis.FA4SplitContext.Tile.Seed
