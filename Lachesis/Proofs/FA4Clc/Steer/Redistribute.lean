import Proofs.Kit.Barriers.Visits.Register
import Proofs.FA4Clc.Launch

/-! # One register round per warp group, across tile changes -/

namespace Lachesis.FA4Clc.Proof

open Flow Flow.Barriers Front

def redistribution (d : KDecoded) : Nat → Nat :=
  let lines := d.body.zipIdx.filterMap fun z =>
    if z.1.2 matches .setmaxnreg then some z.2 else none
  let miss := d.body.length
  fun g => lines.getD (if g < 2 then 1 else if g = 2 then 2 else 0) miss

def rounds (d : KDecoded) :=
  (Register.station (redistribution d)).check description d.body 50000 budget.liveness

theorem registerSites :
    (decodeKernelText text).toOption.map rounds = some true := by native_decide

theorem registerWords {d : KDecoded} {ℓ : KLaunch}
    {runs : Fin ℓ.nctas × Fin ℓ.nthreads → List (StepOut Loc)}
    {E : Type} {G : Exec (ids (Fin ℓ.nctas × Fin ℓ.nthreads) Nat Nat Loc) E}
    {g : Exec.Protocol.Schedule Cut Exec.Protocol.LocalWord Nat}
    (e : Checked d g) (ok : rounds d) (block : ℓ.block = (512,1,1)) (single : ℓ.cluster = (1,1,1))
    (hr : (ℓ.prog d).Runs runs) (he : (ℓ.prog d).Executes runs G) (ha : G.Admitted)
    (j w : Nat) : G.Protected (.wg j w) ((ℓ.prog d).Complete runs) := by
  classical
  choose x prefer using fun t => prefer_exit (hr.1 t)
  have B := e.blocks ℓ block single
  have hw : ℓ.nthreads % 128 = 0 := by rw [B.threads]; rfl
  exact Register.protect B.unpaired hw (Station.required (tape := x) ok B e.ready hr) hr he ha prefer j w

#print axioms registerWords
#print axioms registerSites
end Lachesis.FA4Clc.Proof
