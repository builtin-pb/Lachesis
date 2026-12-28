import Kernels.MegaMhc.Text
import Kernels.MegaMhc.Fit
import Kernels.MegaMhc.SafeAll
import Kernels.MegaMhc.Confined
import Kernels.MegaMhc.Rows

/-! # Mega mHC, one stream of cooperative grids

Both statements are proved. This is the edited text. Its products
use Layout F, the 64-row TF32 product, of Model.Step. See host.md for what a
caller gets, and order.md for the argument.

With 80 hidden blocks and 148 SMs, the default 20-split, 3-partition text
serves 415–448, 897–960, 1409–1472, …, 8001–8448 and 8513–2²⁰ local tokens,
so every layer of each full 8192-token step uses this text at these boundaries.
The claim allows any size in 1…2²⁰ with this one text. About half the sizes
in 337…8192 select 16 splits and 2 partitions instead.
A single earlier call using another text on these counters, such as a
4096-token batch, puts the whole stream outside the claim, including its
8192-token calls.
-/

namespace Lachesis.MegaMhc
open Front

theorem claim : LaunchesClaim [text] Contract := claim_of_safe fun _ h => safe h

theorem results : Results text := by
  intro ds hd S hc ha runs hi E G he hG
  have h : Hosted S := ⟨ds, hd, hc, ha⟩
  let X := Run.of h hi he hG
  refine ⟨X.confined, fun hw j g hg => ?_⟩
  have left := all_left h hi he hG hw
  obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.1 hg
  exact ⟨X.left_ready hg fun u _ => left u, fun r hr => X.ways.row (κ := ⟨j, hj⟩) (all_here h hi he hG) (fun u _ => left u) hr⟩

end Lachesis.MegaMhc
