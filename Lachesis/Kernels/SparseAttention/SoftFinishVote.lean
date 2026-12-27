import Kernels.SparseAttention.SoftFinishLog
import Kernels.SparseAttention.Arithmetic
import Kernels.SparseAttention.SoftApprox
import Kernels.SparseAttention.OutputPlan

/-! # Zero sink, reciprocal and the warp-wide gate to the epilogue -/

namespace Lachesis.SparseAttention
open Front Lachesis.Flow Soft
variable {k : KLaunch} {d : KDecoded} {t : Thread k}

def Tree.softReciprocal (t : Thread k) (shift u : Nat) (next : Bool → Nat → Tree) : Tree :=
  param k 64 8 <|
  remember (fun f => ∃ y a g, G .sub [negInf,shift] y ∧ Float.Holds .ex2 false [y] a ∧
    G .add [u,a] g ∧ Float.Holds (.div false) false [one,g] (f 0)) fun f =>
  vote t 1201 (cmp ⟨true,false,true,true⟩ u 0) fun live => next live (f 0)

namespace Walk

set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
set_option pp.maxSteps 300

theorem softReciprocal (h : Setup k d) {r p i top shift u n m : Nat} {next : Bool → Nat → Tree}
    (hi : i < 2^28) (cont : ∀ (live : Bool) (a : Nat), a < 2^32 →
      Walk (env k d t) n 1202 (m+1) (Output.inRegs t r i live a ++ row t r p (i+1)) (next live a)) :
    Walk (env k d t) (n+25) 1177 m (sumRegs t r p i top shift u)
      (Tree.softReciprocal t shift u next) := by
  have T := h.ofText t
  have lim : i+3 < 2^32 := by omega
  refine Go.alu T rfl rfl rfl rfl rfl (w := i+3) (by rw [a_add,Nat.mod_eq_of_lt lim]) ?_
  refine Go.alu T rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu T rfl rfl rfl rfl rfl (div3 lim) ?_
  refine Go.alu T rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu T rfl rfl rfl rfl rfl (w := i%3) (by rw [mod3 lim]; omega) ?_
  refine param h rfl rfl rfl (by decide) ?_
  rw [h.host.noSink]
  refine Go.alu T rfl rfl rfl rfl rfl (w := 1) rfl ?_
  refine Go.alu T rfl rfl rfl rfl rfl (w := t.2.val) rfl ?_
  refine Go.alu T rfl rfl rfl rfl rfl (a_low (k := 6) rfl (by decide)) ?_
  refine Go.alu T rfl rfl rfl rfl rfl (w := 0) (by rw [a_geu,ind_zero (by omega)]) ?_
  refine Go.alu T rfl rfl rfl rfl rfl (w := negInf) rfl ?_
  refine Go.alu T rfl rfl rfl rfl rfl (w := 1) rfl ?_
  refine Go.taken T rfl rfl rfl (by decide) ?_
  refine Go.mono (n := n+8) ?_ (by omega)
  refine Go.any T rfl rfl rfl rfl (AluOp.gives_total _ (by decide) _) fun y hy => ?_
  refine approx h rfl rfl rfl rfl fun a ha => ?_
  refine Go.any T rfl rfl rfl rfl (AluOp.gives_total _ (by decide) _) fun g hg => ?_
  refine Go.alu T rfl rfl rfl rfl rfl (w := one) rfl ?_
  refine approx h rfl rfl rfl rfl fun b hb => ?_
  refine Go.alu T rfl rfl rfl rfl rfl (compareFlag _ _ _) ?_
  refine remember h rfl rfl rfl rfl (AluOp.gives_total _ (by decide) _) fun mask hm => ?_
  have eq : mask = full := (gives_apply rfl).mp hm
  subst mask
  refine ⟨fun _ => b,⟨y,a,g,hy,ha,hg,hb⟩,?_⟩
  refine vote h rfl rfl rfl rfl fun live => ?_
  refine Go.sel ?_ (cont live b hb.1)
  repeat' first | refine And.intro rfl ?_ | exact True.intro

end Walk
end Lachesis.SparseAttention
