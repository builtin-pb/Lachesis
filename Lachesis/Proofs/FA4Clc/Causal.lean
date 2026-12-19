import Proofs.FA4Clc.Cues
import Proofs.FA4Clc.Zoning

/-! # All lanes of the causal program and its deterministic response exchanges -/

namespace Lachesis.FA4Clc.Proof

open Front Flow.Barriers

def verify (d : KDecoded) := check d && checkReservations d

theorem verified : (decodeKernelText text).toOption.map verify = some true := by native_decide

set_option maxHeartbeats 800000 in
theorem identified {d : KDecoded} (hd : decodeKernelText text = .ok d) :
    ∃ g, Checked d g ∧ steering d g ∧ ∃ a, cues.Free description d g a ∧
      Startup description.crew .boot a 0 1 counters ∧ ExpectSkippable g ∧ response.Accepted input d ∧
      Recycle a (.mb 2336) (.mb 2344) 14 16 :=
  projected (d := d) (single_of hd).2 (Bool.and_eq_true_iff.mp (FA4.of_decode verified hd)).1

set_option maxHeartbeats 800000 in
theorem spaces {d : KDecoded} (hd : decodeKernelText text = .ok d) :
    (Band.audit reservations).Covered description.crew d.body :=
  Watch.certified (Bool.and_eq_true_iff.mp (FA4.of_decode verified hd)).2

#print axioms identified
end Lachesis.FA4Clc.Proof
