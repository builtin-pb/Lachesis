import Proofs.Snapshot.Shared.Project.Repeated
import Proofs.Snapshot.Shared.Project.Series

/-! # Form the meeting word of a counted subloop -/

namespace Lachesis.Project.Trace
open Flow Warp

variable {L : Type} {e : Env Nat L} {rs : List (StepOut L)}
  {x : Trace e rs} {a b i j n : Nat} {w : List Nat}

theorem Score.last (path : x.Passage i j a b) (quiet : meeting e.code b = false) :
    x.Score j (j+1) [] := by
  apply skip (Nat.le_succ _)
  intro r lo hi live
  obtain rfl : r = j := by omega
  rwa [path.endAt live.le]

theorem Series.score [DecidableEq L] {inv : Nat → Values} {pos : Nat → Nat}
    (z : x.Series i j a b n inv pos) (ok : Score.scan a b w e.code)
    (branch : meeting e.code b = false) : x.Score i j (blocks w n) := by
  rw [← z.init,← z.final]
  apply Score.repeatVisits
  intro r lt
  obtain ⟨start,path⟩ := z.visit r lt
  have word := (Score.of_passage path (fun le => (start le).1) ok).join (Score.last path branch)
  rw [List.append_nil, Nat.sub_add_cancel (show 1 ≤ pos (r+1) from (Nat.zero_le (pos r)).trans_lt (z.grows (Nat.lt_succ_self r)))] at word
  exact word

end Lachesis.Project.Trace
