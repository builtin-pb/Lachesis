import Kernels.FA4SplitContext.CorrOverlayTrace
import Kernels.FA4SplitContext.CorrOverlayIndex
import Kernels.FA4SplitContext.MatrixExact
import Kernels.FA4SplitContext.CombineForecast
import Kernels.FA4SplitContext.StreamSource

/-! # Recovering both ends of the matrix order from the events -/
namespace Lachesis.FA4SplitContext.Corr.Fix.Overlay
open Front Flow Exec Prepare Tile
open Dispatch (Location Record)
variable {S : Launches} {c : FA4SplitContext.Call} {p f a : Launched}
  {H : History c S p f a} {t s : S.Thread} {u b k i d n : Nat} {r : Record}
  {e j w : H.E} {v : Val} {z : State} {op : AsyncOp}

private theorem issue_mem (ev : H.X.ev j = .own t (t,k) 0 (.issue op))
    (hr : (H.runs t)[k]?=some r) : Ev.issue op ∈ r.own.flatten := by
  obtain ⟨_,_,eq,at_⟩ := H.own ev
  cases eq
  rw [ownAt,hr,Option.bind_some] at at_
  obtain ⟨st,hs,hj⟩ := Option.bind_eq_some_iff.mp at_
  exact List.mem_flatten.mpr ⟨_,List.mem_of_getElem? hs,List.mem_of_getElem? hj⟩

theorem stamp (ev : H.X.ev j = .own t (t,k) 0 (.issue .commit))
    (sig : H.X.ev e = .unit j (.signal (shared t.2.1.val (160+8*u) 8) (.mb 1 0) v)) :
    ∃ r, (H.runs t)[k]?=some r ∧ Stamped t.2.1.val u r := by
  obtain ⟨_,_,_,hn,_⟩ := H.graph
  obtain ⟨_,_,eq,named,_⟩ := Prog.own_name hn ev
  cases eq
  obtain ⟨_,_,_,_,r,⟨ls,y⟩,_,hr,hx,link,same⟩ := Prog.unit_name hn sig
  cases named.symm.trans link
  refine ⟨r,hr,issue_mem ev hr,v,?_⟩
  obtain ⟨st,hs,hj⟩ := Option.bind_eq_some_iff.mp hx
  have mem : (⟨ls,y⟩ : Access Location Nat .unit) ∈ r.unit.flatten := List.mem_flatten.mpr
    ⟨st,List.mem_of_getElem? hs,List.mem_of_getElem? hj⟩
  cases y <;> simp only [Access.signal,Op.mapR,Access.mk.injEq] at same
  all_goals try contradiction
  all_goals obtain ⟨rfl,q⟩ := same
  all_goals cases q
  exact mem

theorem posted {P : Combine.Path H t (Matrix.working c p f t b) z n}
    (ok : Combine.Checked P (Matrix.working c p f t b).length)
    (ht : t.1.val=1) (warp : t.2.2.val/32=12) (hu : u<2)
    (ev : H.X.ev j = .own t (t,k) 0 (.issue .commit))
    (sig : H.X.ev e = .unit j (.signal (shared t.2.1.val (160+8*u) 8) (.mb 1 0) v)) :
    Posted H t.2.1.val u j := by
  obtain ⟨r,hr,fire⟩ := stamp ev sig
  have unit : r.unit ≠ [] := by
    intro bad
    obtain ⟨_,_,mem⟩ := fire
    simp [bad] at mem
  obtain ⟨_,_,pt,get,shape⟩ := Combine.at_point P (ok.seen ev) hr (by rintro rfl; exact unit rfl)
  obtain ⟨ι,sched⟩ := schedule (p:=p) (b:=b) (c:=c) (f:=f) (t:=t) (winner get shape unit)
  rw [index sched hu get shape fire] at pt
  exact ⟨t,k,b,ι,ht,rfl,ev,sched,warp,z,n,P,ok,pt⟩

theorem elected {u : S.Thread}
    (ht : t.1.val=1) (hu : u.1.val=1) (same : t.2.1.val=u.2.1.val)
    (wt : t.2.2.val/32=12) (wu : u.2.2.val/32=12)
    (win : elect f t = (S.prog.env t).lane) (win' : elect f u = (S.prog.env u).lane) : t=u := by
  have eq : elect f t = elect f u := by rw [elect,elect,same,wt,wu]
  rw [win,win'] at eq
  have lanes := congrArg Fin.val eq
  rw [Tile.lane,Tile.lane] at lanes
  exact Combine.same_thread (ht.trans hu.symm) same (by omega)

theorem Posted.early (post : Posted H s.2.1.val u w) (hu : u<2)
    {P : Combine.Path H s (Matrix.working c p f s b) z n}
    (ok : Combine.Checked P (Matrix.working c p f s b).length)
    (hs : s.1.val=1) (warp : s.2.2.val/32=12)
    (ev : H.X.ev j = .own s (s,i) 0 (.issue (.mma d (128,64) false)))
    (hr : (H.runs s)[i]?=some r) (unit : r.unit ≠ []) : H.X.po j w := by
  obtain ⟨t,k,b',ι,ht,same,commit,sched,wt,_,_,Q,good,pos⟩ := post
  have ne : r ≠ ⟨[],[]⟩ := by rintro rfl; exact unit rfl
  have ws : elect f s = (S.prog.env s).lane := by
    obtain ⟨_,_,_,get,shape⟩ := Combine.at_point P (ok.seen ev) hr ne
    exact winner get shape unit
  have wt' : elect f t = (S.prog.env t).lane := by
    obtain ⟨_,_,get,shape,_,_,mem⟩ := scheduled sched hu
    exact winner get shape (by intro bad; simp [bad] at mem)
  obtain rfl := elected ht hs same wt warp wt' ws
  obtain ⟨_,_,pt,get,shape⟩ := Combine.at_point Q (good.seen ev) hr ne
  exact H.po ev commit (.inl ((pt.order pos).mpr
    (query_before sched hu get shape unit (issue_mem ev hr))))

end Lachesis.FA4SplitContext.Corr.Fix.Overlay

#print axioms Lachesis.FA4SplitContext.Corr.Fix.Overlay.Posted.early
