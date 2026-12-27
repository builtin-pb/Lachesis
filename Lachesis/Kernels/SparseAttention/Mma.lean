import Kernels.SparseAttention.MmaRows
import Kernels.SparseAttention.PrologueDefs

/-! # Warp eight

One lane issues every weight-stationary product of the CTA. The
remaining lanes reach the exit via the rotary warp test. -/

namespace Lachesis.SparseAttention
open Front Flow SparseAttention.Mma

variable {k : KLaunch} {d : KDecoded} {t : Thread k} {m : Nat}

def Tree.issuer (t : Thread k) (xs : List Nat) : Tree :=
  elect t 2430 (if elected t then param k 72 8 (param k 24 4 (issueRows k t.1 t.1 0 0 xs)) else exit)

namespace Walk
set_option maxRecDepth 4096
set_option maxHeartbeats 1500000

private theorem issueStart (h : Setup k d) {xs : List Nat} (jobs : Jobs k t.1 xs)
    (budget : 32*xs.length < 2^28) :
    Walk (env k d t) (6969*xs.length+35) 2435 m (common t)
      (Tree.param k 72 8 (Tree.param k 24 4 (Tree.issueRows k t.1 t.1 0 0 xs))) := by
  have T := h.ofText t
  refine Go.alu T rfl rfl rfl rfl rfl rfl ?_
  refine param h (o := 72) rfl rfl rfl (by decide) ?_
  refine param h (o := 24) rfl rfl rfl (by decide) ?_
  iterate 12 refine Go.alu T rfl rfl rfl rfl rfl rfl ?_
  refine Go.unpack T rfl rfl rfl ?_
  iterate 5 refine Go.alu T rfl rfl rfl rfl rfl rfl ?_
  refine Go.unpack T rfl rfl rfl ?_
  iterate 11 refine Go.alu T rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel ?_ (issueRows (p := 0) (I := 0) h jobs (h.cta t) (by omega))
  repeat' first | refine And.intro rfl ?_ | exact True.intro

theorem issuer (h : Setup k d) {xs : List Nat} (jobs : Jobs k t.1 xs)
    (hw : wp t = 8) (budget : 32*xs.length < 2^28) :
    Walk (env k d t) (6969*xs.length+43) 2427 m (common t) (Tree.issuer t xs) := by
  have T := h.ofText t
  iterate 3 refine Go.alu T rfl rfl rfl rfl rfl rfl ?_
  refine elect h rfl rfl rfl rfl ?_
  by_cases he : elected t
  · rw [ite_eq_left he]
    refine Go.aluYes T rfl rfl rfl rfl rfl rfl rfl
      (show (if elected t then 1 else 0) ≠ 0 by rw [ite_eq_left he]; decide) ?_
    iterate 2 refine Go.alu T rfl rfl rfl rfl rfl rfl ?_
    refine Go.past T rfl rfl rfl rfl ?_
    refine Go.sel ?_ (issueStart h jobs budget)
    repeat' first | refine And.intro rfl ?_ | exact True.intro
  · rw [ite_eq_right he]
    refine Go.aluNo T rfl rfl rfl (show (if elected t then 1 else 0) = 0 from ite_eq_right he) ?_
    iterate 2 refine Go.alu T rfl rfl rfl rfl rfl rfl ?_
    refine Go.taken T rfl rfl rfl (show 1 ≠ 0 by decide) ?_
    refine Go.alu T rfl rfl rfl rfl rfl (w := 8) (by rw [hw]; rfl) ?_
    refine Go.alu T rfl rfl rfl rfl rfl (w := 1) rfl ?_
    refine Go.taken T rfl rfl rfl (by decide) ?_
    exact exit h rfl rfl

#print axioms issuer
end Walk
end Lachesis.SparseAttention
