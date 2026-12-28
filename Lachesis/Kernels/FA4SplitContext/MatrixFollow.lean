import Kernels.FA4SplitContext.MatrixMatched

/-! # A certificate for following a load to its wait

The sum of the current meeting number and the remaining meetings
identifies the wait. Positivity before that wait must also hold
when the record in question ends the issued prefix. -/
namespace Lachesis.FA4SplitContext.Tile.Matrix.Tensor
open Front Flow
open Dispatch (Location Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {t : S.Thread} {s z : State} {r : Record}
  {i j k m n q pc : Nat} {o : Offer} {ins : Offers}

structure Follow (H : History c S p f a) where
  P : S.Thread → State → Prop
  seed : ∀ {t : S.Thread} {s : State}, t.1.val = 1 → s.pc = 31 →
    Knows s (baseRegs c t.2.2.val t.2.1.val (t.2.2.val/32)) → P t s
  step : ∀ {t : S.Thread} {s z r}, P t s → t.1.val = 1 → body s.pc →
    Next (S.prog.env t) s r z → z.pc < 5309 → P t z
  remaining : Nat → Nat
  ending : Nat → Nat
  active : State → Prop
  start : ∀ {t : S.Thread} {s z r l o ins}, P t s → t.1.val = 1 → body s.pc →
    Next (S.prog.env t) s r z → Warp.MeetR r l o ins →
    running s.pc → ¬stop (lineAt s.pc) → active s
  walk : ∀ {t : S.Thread} {s z r}, P t s → t.1.val = 1 → body s.pc →
    Next (S.prog.env t) s r z → active s → ¬stop (lineAt s.pc) →
    (z.pc < 5309 → active z ∧ z.meets + remaining z.pc = s.meets + remaining s.pc ∧
      ending z.pc = ending s.pc) ∧
    (∀ l o ins, Warp.MeetR r l o ins → 0 < remaining s.pc)
  atEnd : ∀ {s}, active s → stop (lineAt s.pc) → remaining s.pc = 0 ∧ ending s.pc = s.pc

end Lachesis.FA4SplitContext.Tile.Matrix.Tensor
