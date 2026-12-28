import Kernels.MegaMhc.Heads
import Kernels.MegaMhc.Row

/-! # What the items of a leg say of its numbers

The interface between the runs and the arithmetic of a row: a leg's numbers `ρ` satisfy `Gave` for each line of floats, and a warp's lanes swap as `Swapped` says. -/

namespace Lachesis.MegaMhc
open Front Flow

/-- What an unguarded line of arithmetic leaves is one of the results that the model allows. -/
def Item.Gave (ρ : Valuation) (it : Item) : Prop :=
  match (lines it.pc).2 with
  | .alu op _ _ => op.gives (it.args.map (·.eval ρ)) (ρ (told it.o 0))
  | .approx fn ftz _ _ => Float.Holds fn ftz (it.args.map (·.eval ρ)) (ρ (told it.o 0))
  | _ => True

def Log.Gave (ρ : Valuation) (P : Log) : Prop := ∀ it ∈ P.items, it.on = none → it.Gave ρ

/-- The lane that lane `l` hears at a shuffle with the operands `a, b, c`. -/
def hears : ShflMode → Nat → Nat → Nat → Nat := fun md l b c => (shflSrc md l b c).1 % 32

/-- The shuffles of a leg, in order. -/
noncomputable def Log.shfls (P : Log) : List Item := P.items.filter fun it => match (lines it.pc).2 with | .shfl .. => true | _ => false

/-- A warp's lanes are on the legs `P l` with the numbers `ρ l`: at the `n`-th shuffle each hears what the lane it asks offers there. -/
def Swapped (P : Nat → Log) (ρ : Nat → Valuation) : Prop :=
  ∀ (n l : Nat) (a : Item), l < 32 → (P l).shfls[n]? = some a →
    ∀ md d p x b c m, (lines a.pc).2 = .shfl md d p x b c m → ∀ tb tc tx tm, a.args = [tx, tb, tc, tm] →
      ∀ b', (P (hears md l (tb.eval (ρ l)) (tc.eval (ρ l)))).shfls[n]? = some b' → ∀ ty ts, b'.args = ty :: ts →
        ρ l (told a.o 0) = ty.eval (ρ (hears md l (tb.eval (ρ l)) (tc.eval (ρ l)))) % 2 ^ 32

end Lachesis.MegaMhc
