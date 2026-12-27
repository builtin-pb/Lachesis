import Kernels.SparseAttention.HangIssue

/-! # The grant, permit and return on one CTA allocator

There are three possible updates. Their ranks are fixed even when
some are missing from the execution. -/

namespace Lachesis.SparseAttention.History
open Front Warp Exec Progress

variable {k : KLaunch} {d : KDecoded} {H : History k d} {c n m : Nat} {x y : H.E}

inductive Pool (H : History k d) (c : Nat) : Nat → H.E → Prop
  | grant {t : Thread k} {i : Nat} {v : Told} {q : Pick} {x : H.E}
      (hw : wp t = 2) (hl : ln t = 0) (hc : t.1.val = c)
      (hr : (H.runs t)[i]? = some (grantRecord t v q))
      (ev : H.X.ev x = .own t (t,i) 2 (.acc ⟨[.alloc t.1 1],.rmw .weak (.alloc (q.num 0) 16)
        (some (.wait (.room 16))) (v.own 2)⟩))
      (legal : (Cond.room 16).eval (v.own 2) = some true → (v.own 2).fits (q.num 0) 16) :
      Pool H c 0 x
  | release {t : Thread k} {i : Nat} {v : Told} {r : Rec} {x : H.E}
      (hw : wp t = 2) (hl : ln t = 0) (hc : t.1.val = c)
      (hr : (H.runs t)[i]? = some r)
      (shape : r = releaseRecord t v ∨ r = (releaseRecord t v).fail)
      (ev : H.X.ev x = .own t (t,i) 2
        (.acc ⟨[.alloc t.1 1],.rmw .weak (.relinquish 0) none (v.own 2)⟩)) :
      Pool H c 1 x
  | free {t : Thread k} {i m : Nat} {v : Told} {r : Rec} {x : H.E}
      (hw : wp t = 3) (hl : ln t = 0) (hc : t.1.val = c)
      (hr : (H.runs t)[i]? = some r)
      (shape : r = returnRecord t m v ∨ r = (returnRecord t m v).fail)
      (last : m+1 = (H.agenda t).length)
      (ev : H.X.ev x = .own t (t,i) 2
        (.acc ⟨[.alloc t.1 1],.rmw .weak (.dealloc 0 0 16) none (v.own 2)⟩)) :
      Pool H c 2 x

theorem pool (hi : ¬H.X.IsInit x) (hl : H.X.In x (.alloc c 1)) : ∃ n, H.Pool c n x := by
  obtain ⟨t,i,hc,zero,r,y,hr,ch,hit,ev⟩ := alloc hl hi
  cases ch with
  | grant w v q legal =>
    simp [grantRecord,Tree.met,Tree.allocTail,zero] at hit
    subst y
    exact ⟨0,.grant w zero hc hr ev legal⟩
  | release w v shape =>
    refine ⟨1,.release w zero hc hr shape ?_⟩
    rcases shape with rfl|rfl <;> simp [releaseRecord,shaped,Tree.met,StepOut.fail] at hit
    all_goals subst y; exact ev
  | free w m last v shape =>
    refine ⟨2,.free w zero hc hr shape last ?_⟩
    rcases shape with rfl|rfl <;> simp [returnRecord,shaped,Tree.met,StepOut.fail] at hit
    all_goals subst y; exact ev

theorem Pool.mode (p : H.Pool c n x) :
    H.X.Reads x ∧ H.X.Writes x ∧ H.X.obj x = true ∧ H.X.fp x = [.alloc c 1] ∧
    H.X.proxy x = .generic ∧ ¬H.X.IsInit x ∧ ¬H.X.mbUpdate x := by
  rcases p with ⟨_,_,rfl,_,ev,_⟩|⟨_,_,rfl,_,_,ev⟩|⟨_,_,rfl,_,_,_,ev⟩ <;>
    simp [Exec.Reads,Exec.Writes,Exec.obj,Exec.fp,proxy,IsInit,mbUpdate,upd?,Exec.acc?,ev,
      Op.reads,Op.writes,Op.mapR,Op.obj,Upd.obj,Ev.fp]

theorem Pool.rank_eq (p : H.Pool c n x) (q : H.Pool c m x) : n = m := by
  rcases p with ⟨_,_,_,_,ev,_⟩|⟨_,_,_,_,_,ev⟩|⟨_,_,_,_,_,_,ev⟩ <;>
    rcases q with ⟨_,_,_,_,ev',_⟩|⟨_,_,_,_,_,ev'⟩|⟨_,_,_,_,_,_,ev'⟩ <;>
    first | rfl | cases ev.symm.trans ev'

private theorem Pool.slot (p : H.Pool c n x) :
    ∃ (t : Thread k) (i : Nat) (r : Rec) (a : Access Loc Empty .thread), t.1.val = c ∧
      wp t = (if n = 2 then 3 else 2) ∧ ln t = 0 ∧
      (H.runs t)[i]? = some r ∧ Charge H t r ∧ H.X.ev x = .own t (t,i) 2 (.acc a) ∧
      ∃ m o ins, MeetR r (.meet t.1 (wp t) full m) o ins ∧
        m = if n = 0 then 2 else if n = 1 then 4 else (H.agenda t).length-1 := by
  cases p with
  | grant w l c hr ev legal =>
    exact ⟨_,_,_,_,c,w,l,hr,.grant w _ _ legal,ev,2,_,_,⟨0,0,rfl⟩,rfl⟩
  | @release t i v _ _ w l c hr shape ev =>
    refine ⟨_,_,_,_,c,w,l,hr,.release w _ shape,ev,4,⟨124,0⟩,v.ins,⟨0,0,?_⟩,rfl⟩
    rcases shape with rfl|rfl <;> rfl
  | @free t i m v r _ w l c hr shape last ev =>
    refine ⟨_,_,_,_,c,w,l,hr,.free w _ last _ shape,ev,m,⟨2150,Nat.pair 512 0⟩,v.ins,⟨0,0,?_⟩,?_⟩
    · rcases shape with rfl|rfl <;> rfl
    · simp; omega

theorem Pool.unique (p : H.Pool c n x) (q : H.Pool c n y) : x = y := by
  obtain ⟨t,i,r,a,hc,w,zero,hr,ch,ex,m,_,_,meet,eq⟩ := p.slot
  obtain ⟨u,j,s,b,hc',w',zero',hs,_,ey,m',_,_,other,eq'⟩ := q.slot
  obtain rfl := same_leader (hc'.trans hc.symm) (w'.trans w.symm) (zero'.trans zero.symm)
  have count := (Loc.meet.inj (H.count hr meet).choose_spec).2.2.2
  have count' := (Loc.meet.inj (H.count hs other).choose_spec).2.2.2
  obtain rfl := H.once hr hs meet other (count.symm.trans ((eq.trans eq'.symm).trans count'))
  have am : Loc.alloc c 1 ∈ a.fp := by
    simpa [Exec.In,Exec.fp,ex,Ev.fp] using
      (show H.X.In x (.alloc c 1) by simp [Exec.In,p.mode.2.2.2.1])
  have bm : Loc.alloc c 1 ∈ b.fp := by
    simpa [Exec.In,Exec.fp,ey,Ev.fp] using
      (show H.X.In y (.alloc c 1) by simp [Exec.In,q.mode.2.2.2.1])
  obtain ⟨_,inj,_,hn,_⟩ := H.graph
  obtain ⟨_,j,hj,nx,hx⟩ := Prog.own_name hn ex
  obtain ⟨_,l,hl,ny,hy⟩ := Prog.own_name hn ey
  cases hj; cases hl
  rw [own_at hr] at hx hy
  obtain rfl := (ch.owner zero hx am).2.2
  obtain rfl := (ch.owner zero hy bm).2.2
  exact inj (nx.trans ny.symm)

end Lachesis.SparseAttention.History
#print axioms Lachesis.SparseAttention.History.Pool.unique
