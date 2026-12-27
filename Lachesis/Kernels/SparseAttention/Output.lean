import Kernels.SparseAttention.OutputStart
import Kernels.SparseAttention.OutputLoad
import Kernels.SparseAttention.OutputVectors
import Kernels.SparseAttention.OutputSend

/-! # The softmax warps' output epilogue, PCs 1202–2128 -/

namespace Lachesis.SparseAttention.Walk
open Front Lachesis.Flow Output

variable {k : KLaunch} {d : KDecoded} {t : Thread k} {b : Regs} {q : Tree}
  {r i n m a : Nat} {live : Bool}

set_option maxRecDepth 8192
set_option maxHeartbeats 1100000
set_option pp.maxSteps 200

private theorem oFinish (h : Setup k d) (hb : ∀ x v, b.lookup x = some v → x < 1557)
    (hk : Keeps (inRegs t r i live a ++ b) b)
    (cont : Walk (env k d t) n 2129 m b q) :
    Walk (env k d t) (n+1) 2128 m (resume t r i 3 live a ++ b) (Tree.oCommit q) := by
  have tail : Walk (env k d t) n 2129 m (base t r i ++ b) q := by
    intro st hs
    refine cont st ⟨hs.pc,hs.mt,?_,trivial⟩
    intro x v hx
    apply hs.kn
    have known := hk.lookup hx
    have small := hb x v hx
    have skip : ([(1557,a),(1560,live.toNat)] ++ b).lookup x = b.lookup x := by
      simp only [List.cons_append,List.nil_append,List.lookup_cons,
        beq_eq_false_iff_ne.mpr (by omega : x ≠ 1557),beq_eq_false_iff_ne.mpr (by omega : x ≠ 1560)]
    rw [show inRegs t r i live a = base t r i ++ [(1557,a),(1560,live.toNat)] from rfl,
      List.append_assoc,List.lookup_append,skip] at known
    rw [List.lookup_append]
    exact known
  refine record h (after := fun _ _ st => st.adv) rfl rfl (fun _ _ _ _ => rfl) ?_
  intro st u v hs
  refine ⟨_,hs.next,carry 19 tail hb rfl rfl ?_⟩
  repeat' first | refine And.intro rfl ?_ | exact True.intro

theorem output (h : Setup k d) (hw : wp t < 4) (hr : r < rows k) (ha : a < 2^32)
    (hb : ∀ x v, b.lookup x = some v → x < 1557)
    (hk : Keeps (inRegs t r i live a ++ b) b)
    (cont : Walk (env k d t) n 2129 (m+meets t live) b q) :
    Walk (env k d t) (n+927) 1202 m (inRegs t r i live a ++ b)
      (Tree.output t r i live a q) := by
  refine oStart h hw hb ?_
  refine oLoad (j := 0) h hw (by decide) hb fun xs => ?_
  refine oFirst (xs := xs) h hw ha hb ?_
  refine oBarrier (j := 0) h hw (by decide) hb ?_
  refine oSend (j := 0) h hr (by decide) hb ?_
  refine oLoad (j := 1) h hw (by decide) hb fun ys => ?_
  refine oLater (j := 1) (xs := ys) h hw ha (by decide) hb ?_
  refine oBarrier (j := 1) h hw (by decide) hb ?_
  refine oSend (j := 1) h hr (by decide) hb ?_
  refine oLoad (j := 2) h hw (by decide) hb fun zs => ?_
  refine oLater (j := 2) (xs := zs) h hw ha (by decide) hb ?_
  refine oBarrier (j := 2) h hw (by decide) hb ?_
  refine oSend (j := 2) h hr (by decide) hb ?_
  refine oLoad (j := 3) h hw (by decide) hb fun ws => ?_
  refine oLater (j := 3) (xs := ws) h hw ha (by decide) hb ?_
  refine oBarrier (j := 3) h hw (by decide) hb ?_
  refine oSend (j := 3) h hr (by decide) hb ?_
  refine oFinish h hb hk ?_
  convert cont using 1
  unfold meets; omega

end Lachesis.SparseAttention.Walk

#print axioms Lachesis.SparseAttention.Walk.output
