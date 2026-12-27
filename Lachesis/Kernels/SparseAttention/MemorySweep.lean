import Kernels.SparseAttention.MemoryTraffic

/-! # What a completion carries

An acquired fill is carried by the release fence. The shared
read itself travels on its own completion. -/

namespace Lachesis.SparseAttention.Memory.Input
open Front Progress Exec

variable {k : KLaunch} {d : KDecoded} {H : History k d} {t s : Thread k}
  {r p p' I i j g c z n m o b l h u : Nat} {e x w y q : H.E}
  {S : Cursor} {op : AsyncOp} {v v' : Val} {A B : Job}

theorem Sample.report (O : Order H) (a : Sample H c z e t n r p I b m S op)
    (same : s.1.val = c) (hw : Issuer s) (cell : Bank.Cell o)
    (hz : A ∈ work k H.runs s.1) (give : Pulse s A (Progress.give l o p' 0))
    (site : H.AtTick s i (.arrive o p' 0))
    (head : H.X.ev x = .own s (s,i) 0 (.issue .commit))
    (unit : H.X.ev y = .unit x (.signal (mb s.1 o) (.mb 1 0) v))
    (early : m < l) : H.X.CompletedBy e y := by
  obtain rfl := Bank.one_issuer a.issuer hw (Fin.ext (a.cta.trans same.symm))
  obtain ⟨u,fp,_,hu,read,_⟩ := a.event
  have ni : n < i := by
    refine lt_of_le_of_ne (a.stamp.until O.clock a.prior site cell hz give early) ?_
    rintro rfl
    obtain ⟨R,hr,tag,_⟩ := O.clock.tag site
    have one : ∃ e, R.own[0]? = some [e] := by cases tag <;> exact ⟨_,rfl⟩
    cases CLC.one_own hu head hr one
    cases hu.symm.trans head
    cases a.site.committed
  exact Exec.Issued.reported (x := e) (i := u) (a := op)
    ⟨by rw [issueOf,read],by rw [asyncOp,hu]⟩
    (by rw [obj,acc?,read];rfl) a.site.committed (H.po hu head (.inl ni))
    (by rw [asyncOp,head]) (by rw [issueOf,unit])

theorem Ready.relay (O : Order H) (F : Fences H)
    (ready : Ready H c e m) (same : s.1.val = c) (hw : Issuer s)
    (box : u = 229400 ∨ u = 229408 ∨ u = 229536 ∨ u = 229552)
    (cell : Bank.Cell o)
    (hz : A ∈ work k H.runs s.1) (give : Pulse s A (Progress.give l o p 0))
    (pre : Pulse s A (Progress.wait (l-1) u h))
    (site : H.AtTick s i (.arrive o p 0)) (meet : s.1 = t.1)
    (tick : H.AtTick t j (.wait o (p+1)))
    (head : H.X.ev x = .own s (s,i) 0 (.issue .commit))
    (unit : H.X.ev y = .unit x (.signal (mb s.1 o) (.mb 1 0) v))
    (ew : H.X.ev w = .own t (t,j) 1 (CLC.waited t.1 o (p+1) v'))
    (early : m < l) : H.X.BaseCause e w := by
  have entry : Bank.Cell u := by unfold Bank.Cell;omega
  have rank := O.clock.at_rank site cell hz give
  obtain ⟨f,fi,prev⟩ := O.clock.behind site rank hz pre entry (by omega)
  obtain ⟨z,b,fb,bi,ef⟩ := F.release hw.1 box prev fi head
  have go := Input.relay O meet cell site tick head unit ew ef bi
  obtain ⟨_,ha,q,n,cq,watch,_,acq⟩ := ready.sender s hw same
  have target : ∃ j < b, H.AtTick s j (.wait q n) := by
    rcases (show m ≤ l-1 by omega).eq_or_lt with eq|lt
    · rw [eq] at watch
      cases simultaneous (H := H) ha hz watch pre
      exact ⟨f,fb,prev⟩
    · obtain ⟨j,jf,tag⟩ := O.clock.behind prev (O.clock.at_rank prev entry hz pre) ha watch cq lt
      exact ⟨j,jf.trans fb,tag⟩
  obtain ⟨q,jb,tag⟩ := target
  obtain ⟨a,v,hx⟩ := wait_of O.clock tag ef jb
  have toFence := CausalPo.ordinary (H.po hx ef (.inl jb))
    (by rw [tcgen05,hx];rfl) (by rw [tcgen05,ef])
  exact (acq _ _ _ tag hx).path (toFence.base.trans go)

end Lachesis.SparseAttention.Memory.Input
#print axioms Lachesis.SparseAttention.Memory.Input.Ready.relay
