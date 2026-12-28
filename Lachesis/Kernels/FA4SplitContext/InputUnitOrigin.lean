import Kernels.FA4SplitContext.InputUnitRoute

/-! # Going from a global read to the loader lane
The input event may be the first or the second read of an indirect
copy. Recover the issuer by the record named in the execution. -/
namespace Lachesis.FA4SplitContext.Tile.Input.Async
open Front Flow Exec
open Dispatch (Location Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {t : S.Thread} {r : Record} {k : Nat}
  {e z : H.E} {b : Access Location H.E .unit} {y : Ev Location} {l : Location}

/-- An issued record with a nonempty list of units. -/
def Busy (H : History c S p f a) (t : S.Thread) (z : H.E) :=
  ∃ i y r, H.X.ev z=.own t (t,i) 0 y ∧ (H.runs t)[i]?=some r ∧ r.unit≠[]

theorem issued (ev : H.X.ev e=.unit z b) (who : H.X.thOf e=some t) :
    Busy H t z := by
  obtain ⟨_,_,r,_,hr,busy,mark⟩ := H.issuer ev
  simp only [thOf,ev,mark,Option.some.injEq] at who
  cases who
  exact ⟨_,_,r,mark,hr,busy⟩

theorem raw (ev : H.X.ev e=.unit z b) (mark : H.X.ev z=.own t (t,k) 0 y)
    (hr : (H.runs t)[k]?=some r) :
    (∃ j : Nat, (r.own[0]?).bind (·[j]?) = some y) ∧
    ∃ us ∈ r.unit, ∃ a ∈ us, b.fp=a.fp ∧ b.op.writes=a.op.writes := by
  obtain ⟨name,_,_,hn,_⟩ := H.graph
  obtain ⟨_,_,_,_,_,d,_,get,hy,link,hb⟩ := Prog.unit_name hn ev
  obtain ⟨_,_,eq,named,own⟩ := Prog.own_name hn mark
  cases eq
  cases named.symm.trans link
  cases get.symm.trans hr
  obtain ⟨st,hs,hj⟩ := Option.bind_eq_some_iff.mp hy
  simp only [Access.mk.injEq] at hb
  rw [ownAt,hr,Option.bind_some] at own
  exact ⟨⟨_,own⟩,_,List.mem_of_getElem? hs,d,List.mem_of_getElem? hj,
    hb.1,by rw [← Warp.writes_mapR name,hb.2,Warp.writes_mapR]⟩

theorem loader_step (F : Frame H) (ht : t.1.val=1)
    (ev : H.X.ev e=.unit z b) (who : H.X.thOf e=some t)
    (hit : H.X.In e l) (sp : H.X.space l=.global) : t.2.2.val/32=14 := by
  obtain ⟨i,y,r,mark,hr,busy⟩ := issued ev who
  obtain ⟨_,_,_,pc,kn,run,step⟩ := inspect F ht mark hr (fun q => busy q.1)
  rcases (route H ht).route ht pc kn run step with live|safe
  · obtain ⟨lo,hi⟩ := Bool.and_eq_true_iff.mp live
    exact (atDispatch ht run pc kn).2 (Nat.ble_eq.mp lo) (Nat.blt_eq.mp hi)
  obtain ⟨_,us,hu,a,ha,fp,_⟩ := raw ev mark hr
  rw [In,fp_unit ev,fp] at hit
  obtain ⟨_,mem,rfl⟩ := List.mem_map.mp hit
  rw [H.graph.space] at sp
  exact (safe us hu a ha _ mem sp).elim

end Lachesis.FA4SplitContext.Tile.Input.Async
#print axioms Lachesis.FA4SplitContext.Tile.Input.Async.loader_step
