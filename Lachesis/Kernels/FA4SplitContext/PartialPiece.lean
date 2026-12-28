import Kernels.FA4SplitContext.PartialWords
import Kernels.FA4SplitContext.PartialFinish

/-! # Both publications from one retained row -/

namespace Lachesis.FA4SplitContext.Partial.Totals
set_option maxRecDepth 4096
open Flow
open FA4Causal (value)
open Lachesis.Float (f32)
open Corr.Fix (Final)
local notation "v[" x "]" => value f32 x
variable {B κ M D A O Z : ℝ} {s n x l : Nat} {F : Final}

theorem piece (h : Totals B κ M (v[s]*v[F.ref]) D A O F.total n)
    (pos : 0 < Z) (ref : |Real.log D + Real.log 2*(v[s]*v[F.ref])| ≤ κ+12)
    (fs : (f32.ex false s).fin) (fr : (f32.ex false F.ref).fin)
    (out : F.vector n x) (log : F.log s l) :
    let E := Real.exp (Real.log 2*(v[s]*v[F.ref])) / Z
    Error.Piece B κ M Z (D*E) (A*E) (O*E) l x := by
  have active := Final.active (F:=F) h.denominator h.positive
  obtain ⟨r,recip,mul⟩ := out
  obtain ⟨g,y,z,lg,fma,cast,eq⟩ := log
  rw [Final.recip,Final.divisor,active,a_sel,if_neg (by decide)] at recip
  rw [active,a_sel,if_neg (by decide)] at eq
  subst l
  exact h.published pos ref (h.logarithm fs fr lg fma cast) (h.quotient recip mul)

#print axioms piece
end Lachesis.FA4SplitContext.Partial.Totals
