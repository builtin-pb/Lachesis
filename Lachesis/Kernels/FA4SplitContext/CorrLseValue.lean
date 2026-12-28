import Kernels.FA4SplitContext.PartialWords
import Kernels.FA4SplitContext.CorrTrim
import Kernels.FA4SplitContext.CorrApprox

/-! # Retained sum and maximum to a log-sum
The two copies of the four instructions use identical floating-point
choices, apart from the input and result registers. -/
namespace Lachesis.FA4SplitContext.Corr.Fix
open Front Flow Prepare
open Lachesis.Float (f32)
variable {L : Type} {e : Env Reg L} {n m u : Nat} {b : Regs}
  {tail : List (Entry L)}

set_option maxRecDepth 16384 in
theorem logarithm (code : OfText e forward.line 5309 0) (F : Final)
    (st : u=0 ∨ u=1) (small : Below (5322+24*u) b)
    (total : b.lookup (3187+u) = some F.total)
    (ref : b.lookup (3186+3*u) = some F.ref)
    (nz : b.lookup (3185+5*u) = some F.nz)
    (scale : b.lookup 3153 = some 0x3e47c895)
    (next : ∀ l, F.log 0x3e47c895 l → Walk e n (5258+26*u) m ((5325+24*u,l)::b) tail) :
    Walk e (n+4) (5254+26*u) m b tail := by
  rcases st with rfl|rfl
  all_goals norm_num at total ref nz
  all_goals
    refine Prepare.approx (v:=F.total) code rfl rfl rfl (by simp [vals,opd,total]) fun g hg => ?_
    refine Go.any (ns:=[0x3e47c895,F.ref,g]) code rfl rfl ?_ rfl
      (AluOp.gives_total (.flt .fma f32 1 .rn false false) (by decide) _) fun a ha => ?_
    · simp [vals,opd,List.lookup_cons,scale,ref]
    refine Go.any (ns:=[a,0x3f317218]) code rfl rfl rfl rfl
      (AluOp.gives_total (.flt .mul f32 1 .rn false false) (by decide) _) fun h hh => ?_
    let l := AluOp.selp.apply [h,0xff800000,F.nz]
    refine Go.alu (w:=l) (ns:=[h,0xff800000,F.nz]) code rfl rfl ?_ rfl rfl rfl ?_
    · simp [vals,opd,List.lookup_cons,nz]
    exact trimOne 4 small rfl rfl rfl (next l ⟨g,a,h,hg,ha,hh,rfl⟩)

end Lachesis.FA4SplitContext.Corr.Fix

#print axioms Lachesis.FA4SplitContext.Corr.Fix.logarithm
