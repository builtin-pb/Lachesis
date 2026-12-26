import Kernels.TopkMask.History
import Proofs.Kit.Flow.Rules

/-! # The environment of each launched thread

The host puts two extra instructions after the body for a dependent
launch. Execution starts there and branches to the same PC zero. -/

namespace Lachesis.TopkMask
open Front Flow

/- Decoded body indices. The suffix scan has its own eleven-line
stride in Radix.Scan. Each dependent launch appends a start and a jump. -/
namespace Site
abbrev copyWait : Nat := 182
abbrev copyClear : Nat := 183
abbrev keys : Nat := 345
abbrev seed : Nat := 350
abbrev startWait : Nat := 360
abbrev aux : Nat := 361
abbrev emptyBins : Nat := 383
abbrev localBins : Nat := 433
abbrev sent : Nat := 454
abbrev binWait : Nat := 463
abbrev readBins : Nat := 464
abbrev scanReady : Nat := 468
abbrev fallback : Nat := 560
abbrev voted : Nat := 573
abbrev prefixReady : Nat := 579
abbrev pivot : Nat := 590
abbrev totals : Nat := 646
abbrev last : Nat := 756
abbrev flag : Nat := 769
abbrev cleared : Nat := 782
abbrev length : Nat := 820
abbrev shuffle (i : Nat) := 631 + 2*i
end Site

theorem body_length : text.program.body.length = Site.length := by
  rw [text.body, List.length_map, List.length_range]

namespace History
variable {S : Launches} (H : History S) (t : S.Thread)
include H

theorem code : (S.prog.env t).code = text.program.body ++
    (if t.1.val = 0 then [] else [(none, .asyncWait .start), (none, .bra 0)]) := by
  obtain ⟨κ, c, u⟩ := t
  obtain ⟨_, h⟩ := H.call κ
  rw [← H.program κ]
  change _ = _ ++ (if κ.val = 0 then _ else _)
  simp only [Launches.prog, h.stream.2.2, h.stream.2.1]
  split <;> simp only [List.isEmpty_nil, List.isEmpty_cons, Bool.true_and,
    Bool.false_and, Bool.false_eq_true, ↓reduceIte, List.append_nil] <;> rfl

theorem start : (S.prog.env t).start.pc = if t.1.val = 0 then 0 else Site.length := by
  obtain ⟨κ, c, u⟩ := t
  obtain ⟨_, h⟩ := H.call κ
  change _ = if κ.val = 0 then 0 else Site.length
  simp only [Launches.prog, h.stream.2.2, h.stream.2.1]
  split <;> simp only [List.isEmpty_nil, List.isEmpty_cons, Bool.true_and,
    Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  · rfl
  · change S.launches[κ].d.body.length = Site.length
    rw [H.program κ, body_length]

theorem window : (S.prog.env t).window = 0 := by
  obtain ⟨κ, c, u⟩ := t
  obtain ⟨_, h⟩ := H.call κ
  have hr : S.launches[κ].ℓ.clusters.rank c.val = 0 := by
    change Clusters.rank ⟨_, S.launches[κ].ℓ.cluster⟩ c.val = 0
    rw [h.block.2]
    exact Clusters.rank_one _ _
  simp only [Launches.prog]
  split <;> change S.launches[κ].ℓ.clusters.rank c.val * PTX.ctaSharedWindow = 0 <;>
    rw [hr, Nat.zero_mul]

theorem ofText : OfText (S.prog.env t) text.line Site.length 0 := by
  refine ⟨fun {pc} hp => ?_, H.window t⟩
  have h : pc < Site.length := Nat.blt_eq.mp hp
  rw [H.code, List.getElem?_append_left (by rwa [body_length]), text.body]
  simp [h]

end History
end Lachesis.TopkMask
