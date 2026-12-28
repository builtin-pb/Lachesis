import Kernels.FA4SplitContext.StreamEmpty
import Kernels.FA4SplitContext.InputPhase
import Kernels.FA4SplitContext.InputData
import Kernels.FA4SplitContext.InputMailProtect
import Kernels.FA4SplitContext.InputBottomPhase
import Kernels.FA4SplitContext.PrepareSound
import Kernels.FA4SplitContext.CombineSound

/-! # Each reused phase has been observed
Only the forward launch updates shared mbarriers. Mailbox words
are used once, and all words reused are in the first 316 bytes.
-/
namespace Lachesis.FA4SplitContext.Verification
open Front Exec Tile
variable {c : Call} {S : Launches} {p f a : Launched} {H : History c S p f a}

theorem no_phase (V : Verification H) : ¬H.X.UnwaitedPhase := by
  rintro ⟨e,upd,pos,bad⟩
  obtain ⟨ni,mem⟩ := Mail.update upd
  obtain ⟨t,who,_⟩ := H.by_thread ni
  rcases H.three t with ht|ht|ht
  · exact (Prepare.sound V.F ht who).phase upd
  · obtain ⟨j,hit⟩ := (Foot.check ht who mem).1 upd
    by_cases low : j<316
    · obtain ⟨o,ok,arr⟩ := Input.bottom_phase V.F V.D V.G V.R V.U low hit upd
      exact bad (Input.phase V.F V.D V.G V.R V.U V.C V.K ok arr pos)
    by_cases mail : 2368 ≤ j ∧ j < 2432
    · have zero := V.mail_phase mail.1 mail.2 hit upd
      omega
    exact Input.data_phase V.F V.D V.G V.R V.U V.C V.K V.all
      (by unfold Corr.Fix.Output.used; omega) hit upd
  exact (Combine.sound V.F V.supply V.U ht (V.all t) who).phase upd

end Lachesis.FA4SplitContext.Verification
#print axioms Lachesis.FA4SplitContext.Verification.no_phase
