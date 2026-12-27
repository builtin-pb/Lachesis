import Kernels.SparseAttention.GrantCommit
import Kernels.SparseAttention.MmaProfileLifetime

/-! # The two ends of the Tensor Memory lifetime in any execution prefix -/

namespace Lachesis.SparseAttention
open Front Memory Exec

namespace Grant

variable {k : KLaunch} {d : KDecoded} {H : History k d} {t : Thread k}
    {i w p I h z c : Nat} {e y : H.E} {S : Cursor} {op : AsyncOp}
    {x : Option AsyncOperand} {a b : Bool}

theorem Edge.generic (site : Edge H c y b) :
    H.X.proxy y ≠ .texture ∧ ∀ n, H.X.operand? y ≠ some (.map n) := by
  cases site with
  | grant _ _ _ _ h | free _ _ _ _ _ _ h =>
    exact ⟨by rw [proxy_own h]; nofun, by rw [operand?,acc?,h]; intro; nofun⟩

private theorem together (ne : y ≠ e) (hy : H.X.In y (.cell c h z))
    (he : H.X.In e (.cell c h z)) (grant : Edge H c e false) (free : Edge H c y true) :
    H.X.Cause e y :=
  (ordered grant free).on_cell he hy (by rw [H.graph.space]; rfl) ne.symm
    grant.generic.2 free.generic.2 grant.generic.1 free.generic.1

theorem granted (clock : Bank.Clock H) (grant : Edge H c y false)
    (block : t.1.val = c) (tensor : Tensor H e t i w p I h z S op x b)
    (hit : H.X.In e (.cell c h z)) : H.X.BaseCause y e := by
  obtain ⟨u,head,issued⟩ := tensor.body.head
  obtain ⟨f,j,start,lt,hf⟩ := tensor_after clock hit issued head
  have first := before grant block start hf (.inl (by rw [tcAfterFence,hf]))
  have h : H.X.tcgen05 u = true := by rw [tcgen05,head]; exact tensor.site.tc
  have next := CausalPo.base (.of (H.po hf head (.inl lt)) (.inl (by rw [h]; simp [tcgen05,hf])))
  exact first.path (next.trans (IssueEdge.base ⟨tensor.plain clock hit,issued⟩))

theorem Edge.first (site : Edge H c e false) (O : Order H) (he : H.X.In e (.cell c h z))
    (hy : H.X.In y (.cell c h z)) (ni : ¬H.X.IsInit y) (ne : y ≠ e) :
    H.X.Cause e y := by
  by_cases own : H.X.issueOf y = none
  · obtain ⟨b,other⟩ := edge hy ni own
    cases b
    · exact (ne (other.unique site hy he)).elim
    · exact together ne hy he site other
  obtain ⟨_,_,_,_,_,_,_,_,_,hc,_,t⟩ := tensor O.clock hy own
  obtain ⟨_,_,issued⟩ := t.body.head
  exact (granted O.clock site hc.symm t hy).on_cell he hy (by rw [H.graph.space]; rfl)
    ne.symm site.generic.2 (by rw [t.body.operand]; exact t.site.noMap)
    site.generic.1 (unit_ne_texture issued)

theorem Edge.last (site : Edge H c e true) (O : Order H) (he : H.X.In e (.cell c h z))
    (hy : H.X.In y (.cell c h z)) (ni : ¬H.X.IsInit y) (ne : y ≠ e) :
    H.X.Cause y e := by
  by_cases own : H.X.issueOf y = none
  · obtain ⟨b,other⟩ := edge hy ni own
    cases b
    · exact together ne.symm he hy other site
    · exact (ne (other.unique site hy he)).elim
  obtain ⟨_,_,_,_,_,_,_,_,_,hc,_,t⟩ := tensor O.clock hy own
  obtain ⟨_,_,issued⟩ := t.body.head
  exact (returned_cell O site hc.symm t hy).on_cell hy he (by rw [H.graph.space]; rfl)
    ne (by rw [t.body.operand]; exact t.site.noMap) site.generic.2
    (unit_ne_texture issued) site.generic.1

theorem ends_cell (O : Order H) (site : Edge H c e a) (he : H.X.In e (.cell c h z)) :
    Outer H.X (.cell c h z) e := by
  cases a
  · exact .inl fun _ _ => site.first O he
  · exact .inr fun _ _ => site.last O he
end Grant

theorem Memory.Order.lifetime {k : KLaunch} {d : KDecoded} {H : History k d}
    (O : Order H) : Memory.Lifetime H := by
  intro c h z x _ hit ni own
  obtain ⟨_,site⟩ := Grant.edge hit ni own
  exact Grant.ends_cell O site hit

end Lachesis.SparseAttention
#print axioms Lachesis.SparseAttention.Memory.Order.lifetime
