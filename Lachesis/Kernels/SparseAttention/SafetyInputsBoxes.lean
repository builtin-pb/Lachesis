import Kernels.SparseAttention.SafetyInputsSite

/-! # Query and gather ranks from their stamped transfers -/

namespace Lachesis.SparseAttention.Memory.Input
open Front Progress

variable {k : KLaunch} {d : KDecoded} {H : History k d} {t : Thread k}
    {i j r p I b m n z c g : Nat} {e x : H.E} {S : Cursor} {op : AsyncOp}

private theorem placed {a : Action} {next : Told → Pick → Tree}
    {xs : List Tree.Item} {pos : Nat → Nat}
    (clock : Bank.Clock H) (hz : z < 204800)
    (head : H.X.ev x = .own t (t,pos n) 0 (.issue op))
    (iss : H.X.issueOf e = some x) (hit : H.X.In e (sm c z))
    (ps : Tree.Positions (H.runs t) xs pos)
    (st : Tree.Stamped (H.AtTick t) xs pos)
    (site : Soft.Site xs n m (.ask a next))
    (role : ∀ T R, Effect a.tick R (.ask a next) → Data H.runs t T a.tick R) :
    ∃ T R, Actual H e t (pos n) R T a.tick ∧ Effect a.tick R (.ask a next) := by
  obtain ⟨_,T,_,h⟩ := actualIssue clock hz head iss hit
  obtain ⟨y,hy,hr,obs,_⟩ := site.record ps
  have form : Effect a.tick y.recd (.ask a next) := ⟨rfl,m,y.told,y.pick,obs.effect⟩
  cases Option.some.inj (hr.symm.trans h.recd)
  refine ⟨T,_,⟨hr,h.occurs,role T _ form,?_,h.prior,h.enter⟩,form⟩
  exact fun b hb => Mma.tagged st site hb

theorem qfill {rot : Bool} (clock : Bank.Clock H) (he : (k.prog d).Executes H.runs H.X)
    (w : Mma.Profile t (H.runs t) r p I)
    (vis : Visit k t.1 0 0 (tasks k H.runs t.1) r p I)
    (st : Tree.Stamped (H.AtTick t) w.items w.pos)
    (hw : Issuer t) (hi : i < (Box.Head.q rot).strips)
    (hz : z < 204800)
    (head : H.X.ev x = .own t (t,w.pos (Mma.queryAt rot i)) 0 (.issue .bulkMb))
    (iss : H.X.issueOf e = some x) (hit : H.X.In e (sm c z)) :
    Use H c z e (8*I) := by
  have bound : i < (if rot then 2 else 8) := by cases rot <;> exact hi
  obtain ⟨_,_,body,form⟩ := placed clock hz head iss hit w.placed st (w.query rot bound)
    fun _ _ f => .inl ⟨hw.1,hw.2,r,p,I,vis,.load hi f⟩
  exact .query (query he body hit hz hw vis hi form)

private theorem gatherer {o seat : Nat} (clock : Bank.Clock H)
    (h : H.AtTick t n (.arrive o p seat))
    (lo : 229488 ≤ o) (hi : o < 229536) (pos : 0 < seat) : Gatherer t := by
  obtain ⟨_,rank⟩ := clock.ranked h (show Bank.Cell o from ⟨by omega,by omega⟩)
  obtain ⟨_,_,site⟩ := rank.when_
  cases site with
  | box hw => exact hw
  | _ => omega

theorem gfill (clock : Bank.Clock H) (he : (k.prog d).Executes H.runs H.X)
    (w : Gather.Profile t (H.runs t) r p I)
    (vis : Visit k t.1 0 0 (tasks k H.runs t.1) r p I)
    (st : Tree.Stamped (H.AtTick t) w.items w.pos)
    (hj : j < tiles k r) (hg : g < 4) (hi : i < 8)
    (act : skipped k r j (wp t-4) = false) (hz : z < 204800)
    (head : H.X.ev x = .own t (t,w.pos (Gather.atCopy k r (wp t-4) j g i)) 0 (.issue .bulkMb))
    (iss : H.X.issueOf e = some x) (hit : H.X.In e (sm c z)) :
    Use H c z e (8*(I+j)+2) := by
  have at_ := Gather.copy w hj hg hi act
  have hw := gatherer clock (Mma.tagged st at_ rfl)
    (by unfold Box.target;omega) (by unfold Box.target;omega) (by unfold Box.seat;omega)
  obtain ⟨_,_,body,form⟩ := placed clock hz head iss hit w.placed st at_
    fun _ _ f => .inr (.inl ⟨hw.1,hw.2.1,hw.2.2,r,p,I,vis,j,hj,act,g,hg,i,hi,f⟩)
  exact .gather (gather he body hit hz hw vis hj act hg hi form)

end Lachesis.SparseAttention.Memory.Input
#print axioms Lachesis.SparseAttention.Memory.Input.qfill
#print axioms Lachesis.SparseAttention.Memory.Input.gfill
