import Kernels.GatedDelta.Buffers
import Kernels.GatedDelta.HangDue
import Kernels.GatedDelta.WordsRest
import Kernels.GatedDelta.HeapEnds
import Kernels.GatedDelta.Alike

/-! # The kernel is safe, and a run of it ends -/

namespace Lachesis.GatedDelta
open Front Exec
variable {k : KLaunch} {d : KDecoded}

/-- **Every launch is safe.** -/
theorem safe (h : Setup k d) : (k.prog d).Safe := by
  have hc (H : History k d) : (walks h).toPaths.Checked H := (walks h).checked H
  refine safe_of_histories h (Paths.limit k) (fun H he => Paths.Checked.passes (hc H) he) (fun H he _ t => Paths.Checked.length (hc H) he t) (fun H he _ => ?_) (fun H he _ => ?_) (fun H he hr e l hi _ hl => ?_) (no_hang h hc)
  · obtain ⟨hh,-⟩ := Paths.Checked.halts (hc H) he
    obtain ⟨L⟩ := Paths.Halt.ledger hh (walks_kept h).root
    exact L.in_phase (walks_kept h) (.all he)
  · obtain ⟨hh,-⟩ := Paths.Checked.halts (hc H) he
    obtain ⟨L⟩ := Paths.Halt.ledger hh (walks_kept h).root
    exact fun fed _ hi hm none => L.empty (walks_kept h) (.all he) fed hi hm none
  obtain ⟨σ,hσ,-,-,⟨K⟩⟩ := scene H he
  by_cases hd : Data l
  · exact K.protected_ hσ he hd
  by_cases host : ∃ n o, l = .heap n o
  · obtain ⟨n,o,rfl⟩ := host
    exact Paths.heap_protected h hc H he (K.alike hσ he) hi hl
  · exact words_protected h hc H he hr hi hl hd fun n o e => host ⟨n,o,e⟩

end Lachesis.GatedDelta
#print axioms Lachesis.GatedDelta.safe
