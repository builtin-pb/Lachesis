import Kernels.SparseAttention.HangHouse
import Kernels.SparseAttention.HangNamed

/-! # The first request sees the empty allocator -/

namespace Lachesis.SparseAttention.Progress
open Front Exec Stall

variable {k : KLaunch} {d : KDecoded} {S : Stall k d} {t : Thread k}
  {b : S.E} {i : Nat} {v : Told} {q : Pick} {a : Access Loc Empty .thread}

theorem absent (w : Waiting S t i 2 a b) (hr : (S.H.runs t)[i]? = some (grantRecord t v q))
    (zero : ln t = 0) {x y} (ev : S.H.X.ev x = .own t (t,i) 2 y) : False := by
  obtain ⟨name,inj,_,hn,_⟩ := id S.ex.upTo
  change (S.runs t)[i]? = some _ at hr
  have go {e : S.E} {z : Ev Loc} (h : S.G.ev e = .own t (t,i) 2 z) :
      name e = .own t i 2 0 := by
    obtain ⟨j,n,eq,hj,hy⟩ := Prog.own_name hn h
    obtain rfl := (Prod.mk.inj eq).2
    rw [own_at hr] at hy
    cases n with
    | zero => exact hj
    | succ => simp [grantRecord,Tree.met,Tree.allocTail,zero] at hy
  exact w.waits.1 (inj ((go (S.sub.own_iff.mp ev)).trans (go w.event).symm) ▸ x.2)

theorem no_room (w : Waiting S t i 2
      ⟨[.alloc t.1 1],.rmw .weak (.alloc (q.num 0) 16)
        (some (.wait (.room 16))) (v.own 2)⟩ b)
    (hr : (S.H.runs t)[i]? = some (grantRecord t v q))
    (hw : wp t = 2) (zero : ln t = 0) : False := by
  have first {e : S.H.E} (hl : S.H.X.In e (.alloc t.1 1)) : S.H.X.IsInit e := by
    by_contra ni
    obtain ⟨_,_,ev⟩ := History.given_grant hr hw zero hl ni
    exact absent w hr zero ev
  refine AnswersLast.not_blocked ?_ (S.blocked _ w.waits)
  obtain ⟨z0,hz⟩ := S.H.initial (.alloc t.1 1)
  have ev := w.event
  have only {e : S.H.E} (hl : S.H.X.In e (.alloc t.1 1)) : e = z0 := by
    obtain ⟨l,v,he⟩ := first hl
    obtain rfl : Loc.alloc t.1 1 = l := by simpa [Exec.In, Exec.fp,he] using hl
    exact S.H.graph.init_unique he hz
  have hz' : S.X.ev z0 = .init (.alloc t.1 1) (.tmem [.init]) := hz
  have at_ {l : Loc} (hl : S.G.In b l) : l = .alloc t.1 1 := by
    simpa [Exec.In,Exec.fp,ev,Ev.fp] using hl
  refine ⟨.tmem [.init],rfl,⟨z0,.alloc t.1 1,by simp [Exec.In,Exec.fp,ev,Ev.fp],
    by simp [Exec.Writes,hz'],by simp [Exec.In,Exec.fp,hz'],fun e _ hl co => ?_⟩,
    fun e l hl _ hwl _ => ?_,by simp [Exec.acc?,ev,Op.mapR,Op.withVal,Op.answers]; decide⟩
  · rw [only hl] at co
    exact S.ok.wf.co_irrefl _ co
  · obtain rfl := at_ hl
    rw [only hwl]
    simp [Exec.wv,hz']

end Lachesis.SparseAttention.Progress
#print axioms Lachesis.SparseAttention.Progress.no_room
