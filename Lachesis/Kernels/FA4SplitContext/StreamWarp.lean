import Kernels.FA4SplitContext.StreamVerified
import Kernels.FA4SplitContext.InputCounter
import Kernels.FA4SplitContext.InputReceiving
import Kernels.FA4SplitContext.InputRegister
import Kernels.FA4SplitContext.W15Sound
import Kernels.FA4SplitContext.W15Initialized
import Kernels.FA4SplitContext.MatrixProgressReturns
import Kernels.FA4SplitContext.FMailSetup

/-! # The mailbox producer, including its interaction with the other fifteen warps -/
namespace Lachesis.FA4SplitContext.Verification
open Front Exec
open Dispatch (Location)
variable {c : Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {t u : S.Thread} {w r d e : H.E} {l : Location} {x j : Nat}
variable (V : Verification H)
include V
open Tile

theorem registers {g : Nat} (hx : x<c.grid) (hg : g<4) :
    W15.Adjustments H x g (Input.Reg.site g) :=
  W15.registers (Input.registerLanes V.F V.D V.G V.R V.C V.K V.U V.all) hx hg

theorem scheduler_sound (ht : t.1.val=1) (warp : t.2.2.val/32=15)
    (who : H.X.thOf w=some t) : W15.Proper H w := by
  have A := V.registers (Tile.limits H ht).1 (g:=t.2.2.val/128) (by omega)
  rw [show t.2.2.val/128=3 by omega] at A
  have A' : W15.Adjustments H t.2.1.val (t.2.2.val/128) 180 := by
    rw [show t.2.2.val/128=3 by omega]
    exact A
  exact W15.sound V.F V.D V.G
    (Matrix.Progress.returns V.F V.D V.G V.R V.E V.C V.K)
    (Tile.queries V.F) (κ:=secondIndex H) rfl (barriers V.F) A' ht warp (V.all t) who

theorem scheduler_clean (ht : t.1.val=1) (warp : t.2.2.val/32=15)
    (who : H.X.thOf r=some t) (rf : H.X.rf w l r) (plain : H.X.obj r=false) :
    H.X.wv w ≠ .leftover :=
  W15.initialized V.F V.D V.G (Tile.queries V.F) (κ:=secondIndex H) rfl
    (barriers V.F) ht warp (V.all t) who rf plain

theorem scheduler_order (ht : t.1.val=1) (warp : t.2.2.val/32=15)
    (who : H.X.thOf w=some t) (launch : (H.X.ctaOf d).1=1)
    (wr : H.X.Writes w) (mem : H.X.IsMemOp d) (nd : ¬H.X.IsInit d)
    (hit : H.X.In w l) (there : H.X.In d l)
    (bad : H.X.RaceAt l) (aw : ¬H.X.AtomicWith w d) : False :=
  W15.no_conflict V.F V.D V.G
    (W15.readers V.F V.D V.G (Input.payload V.F V.D V.G V.R V.U))
    (Input.states V.F V.D V.G V.R V.U)
    (Input.counterReaders V.F V.D V.G V.R V.C V.K V.all (Input.unit V.F V.D V.G V.R V.U))
    (Input.registerLanes V.F V.D V.G V.R V.C V.K V.U V.all)
    (κ:=secondIndex H) rfl (barriers V.F) ht warp (V.all t) who launch wr mem nd hit there bad aw

end Lachesis.FA4SplitContext.Verification
#print axioms Lachesis.FA4SplitContext.Verification.scheduler_order
