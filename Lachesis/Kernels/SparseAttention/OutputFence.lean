import Kernels.SparseAttention.SoftBarrier
import Kernels.SparseAttention.Execution

/-! # Crossing from shared stores to a unit's shared operand

The barrier carries the path after the proxy fence. The fence belongs
to the same CTA as the issue, and covers each byte of the read. -/

namespace Lachesis.SparseAttention.History
open Front Exec

variable {k : KLaunch} {d : KDecoded} {H : History k d} {t u : Thread k}
    {wr f issue rd : H.E} {i j n c : Nat} {fp src : List Loc} {a : Val}
    {op : AsyncOp}

theorem source_cause (hc : t.1 = u.1) (write : H.X.ev wr = .own t (t,i) 0
      (.acc ⟨fp,.write .weak n⟩))
    {l : Nat} (fence : H.X.ev f = .own t (t,l) 0 (.fence (.proxy (.sp .shared))))
    (head : H.X.ev issue = .own u (u,j) 0 (.issue op))
    (read : H.X.ev rd = .unit issue ⟨src,.read .weak (.feed .src) a⟩)
    (local_ : ∀ x ∈ src, ∃ o, x = sm u.1 o)
    (lt : i < l) (path : H.X.BasePath f issue) : H.X.Cause wr rd := by
  have wf : H.X.BasePath wr f := (CausalPo.ordinary (H.po write fence (.inl lt))
    (by rw [tcgen05,write]) (by rw [tcgen05,fence])).base
  have ir : H.X.IssueEdge issue rd :=
    ⟨by rw [obj,acc?,read]; rfl,by rw [issueOf,read]⟩
  refine .inl (.cross (by rintro rfl; rw [write] at read; cases read) wf.reach
    (.inl (by rw [proxy,write])) ?_ (path.trans ir.base))
  by_cases async : H.X.proxy rd = .async
  · right
    refine ⟨?_,?_⟩
    · have eq : H.X.originCta rd = H.X.ctaOf f := by
        rw [originCta,read]
        exact (H.graph.own_cta head).trans ((congrArg Fin.val hc.symm).trans (H.graph.own_cta fence).symm)
      rw [eq]
      exact .tail _ (.head _)
    · rw [fence]
      refine ⟨rfl,async,?_⟩
      intro x hit
      rw [In,Exec.fp,read] at hit
      obtain ⟨o,rfl⟩ := local_ _ hit
      obtain ⟨_,_,_,_,_,_,_,space,home,_⟩ := H.graph
      rw [space,home,H.graph.own_cta fence]
      exact ⟨rfl,fun _ => congrArg Fin.val hc.symm⟩
  · left
    rw [proxy,read] at async ⊢
    simp only [Op.operand?, Bool.false_eq_true, ↓reduceIte] at async ⊢
    split_ifs at async ⊢ <;> first | rfl | contradiction

end Lachesis.SparseAttention.History
