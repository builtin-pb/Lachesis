import Kernels.SparseAttention.MemoryTraffic

/-! # Crossing the proxy fence for a shared input -/

namespace Lachesis.SparseAttention.Memory
open Front Progress Exec

variable {k : KLaunch} {d : KDecoded} {H : History k d} {t : Thread k}
  {r p I i j g c z n m o b l h u : Nat} {e x w y q f : H.E}
  {S : Cursor} {op : AsyncOp} {v : Val} {A B : Job}

theorem Shared.space (a : Shared H c e) :
    ∀ l, H.X.In e l → H.X.space l = .shared ∧ H.X.home l = c := by
  intro l hl
  obtain ⟨_,rfl⟩ := a.2 _ hl
  obtain ⟨_,_,_,_,_,_,_,space,home,_⟩ := H.graph
  rw [space,home]
  exact ⟨rfl,rfl⟩

theorem Shared.same (a : Shared H c e) (d' : Shared H c y)
    (hit : H.X.In e (sm c z)) (inside : H.X.In y (sm c z))
    (ne : e ≠ y) (base : H.X.BaseCause e y) : H.X.Cause e y := by
  have ca := ctaOf_shared a.1 a.space (List.ne_nil_of_mem hit)
  have cb := ctaOf_shared d'.1 d'.space (List.ne_nil_of_mem inside)
  exact .inl (base.one_proxy ne (a.1.trans d'.1.symm) (.inr (ca.trans cb.symm)))

theorem Shared.fence (a : Shared H c e) (hit : H.X.In e (sm c z))
    (same : t.1.val = c) (ef : H.X.ev f = .own t (t,i) 0 (.fence (.proxy (.sp .shared)))) :
    H.X.ProxyFence f f e := by
  have cx : H.X.ctaOf f = c := (H.graph.own_cta ef).trans same
  have ca := ctaOf_shared a.1 a.space (List.ne_nil_of_mem hit)
  exact .shared ef a.1 (ca.trans cx.symm) (by rw [cx];exact a.space)

namespace Input

theorem waited (eq : H.X.ev w = .own t (t,i) 1 (CLC.waited t.1 o p v))
    {a : Ev Loc} {stage : Nat} (later : H.X.ev y = .own t (t,j) stage a)
    (plain : H.X.tcgen05 y = false) (lt : i < j) : H.X.BasePath w y :=
  (CausalPo.ordinary (H.po eq later (.inl lt)) (by rw [tcgen05,eq];rfl) plain).base

theorem afterRight (F : Fences H)
    (same : t.1.val = c) (hw : wp t = 8)
    (gen : H.X.proxy e = .generic) (ne : e ≠ y)
    (base : H.X.BaseCause e w) (tick : H.AtTick t i (.wait 229536 p))
    (eq : H.X.ev w = .own t (t,i) 1 (CLC.waited t.1 229536 p v))
    (head : H.X.ev x = .own t (t,j) 0 (.issue op)) (lt : i < j)
    (toUnit : H.X.BasePath x y) (inside : H.X.In y (sm c z)) (async : Shared H c y) :
    H.X.Cause e y := by
  obtain ⟨f,n,a,m,before,between,after,proxy,enter⟩ := F.issuer hw tick lt head
  have pre := base.path (waited eq proxy (by rw [tcgen05,proxy]) before)
  have post : H.X.BasePath f x := by
    cases tc : H.X.tcgen05 x
    · exact (CausalPo.ordinary (H.po proxy head (.inl (between.trans after)))
        (by rw [tcgen05,proxy]) tc).base
    · exact path_after enter (H.po proxy enter (.inl between)) (H.po enter head (.inl after))
        tc (allocator_fence proxy)
  exact .inl (.cross ne pre (.inl gen) (.inr (async.fence inside same proxy)) (post.trans toUnit))

theorem Sample.path (a : Sample H c z y t n r p I b m S op) :
    ∃ u, H.X.ev u = .own t (t,n) 0 (.issue op) ∧ H.X.BasePath u y := by
  obtain ⟨_,_,_,head,read,_⟩ := a.event
  exact ⟨_,head,IssueEdge.base ⟨by rw [obj,acc?,read];rfl,by rw [issueOf,read]⟩⟩

theorem fill_path (a : Fill H c z y t n op) :
    ∃ u, H.X.ev u = .own t (t,n) 0 (.issue op) ∧ H.X.BasePath u y := by
  obtain ⟨_,head,unit⟩ := a.head
  exact ⟨_,head,IssueEdge.base ⟨a.payload.data.1,unit⟩⟩

end Input
end Lachesis.SparseAttention.Memory
#print axioms Lachesis.SparseAttention.Memory.Input.afterRight
