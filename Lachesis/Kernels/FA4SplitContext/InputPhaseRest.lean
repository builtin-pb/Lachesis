import Kernels.FA4SplitContext.InputPhaseQuery
import Kernels.FA4SplitContext.MatrixProgressRearm
import Kernels.FA4SplitContext.SoftRegion

/-! # The idle ticket's lone Q1 expectation

Idle tickets skip every fill. The trailing expectation is therefore the
first update, although an active ticket places that instruction after the
first phase. -/
namespace Lachesis.FA4SplitContext.Tile.Input.Window
open Front Flow Prepare Exec Classical
open Corr.Fix (Block)
open Corr.Fix.Overlay
open Dispatch (Location Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {t : S.Thread}
  {x j i m s : Nat} {e z : H.E} {r : Record}
variable (F : Frame H) (D : W15.Domains H) (G : W15.Setup H)
  (R : ∀ t : S.Thread, t.1.val=1 → Corr.Receipt H t) (U : H.Units)

variable {y : Ev Location} {st : Entry Location} {g : State}

private theorem tail (get : (Loader.resting c p f t)[j]?=some st)
    (shape : st.shape m r) (want : Query.Wanted r) :
    Soft.lead f t=(S.prog.env t).lane ∧ j=(Loader.opening c p f t).length+9 ∧
    st=Tile.release 1358 (shared t.2.1.val 8 8) 49152 := by
  rw [Loader.resting] at get
  by_cases lt : j < (Loader.opening c p f t).length
  · rw [List.getElem?_append_left lt] at get
    have head := (Query.Clears.append.mp
      (Query.Clears.head (c:=c) (p:=p) (f:=f) (t:=t) (b:=0))).1
    exact (head _ (List.mem_of_getElem? get) shape want).elim
  rw [List.getElem?_append_right (by omega)] at get
  generalize eq : j-(Loader.opening c p f t).length=d at get
  by_cases hi : d≤8
  · interval_cases d <;> simp [Loader.drain,Loader.rearm] at get <;> subst st
    all_goals first
      | exact (Query.Plain.load shape want).elim
      | exact (Query.Plain.wait shape want).elim
      | exact (Query.Plain.meeting shape want).elim
  obtain ⟨k,rfl⟩ : ∃ k, d=k+9 := ⟨d-9,by omega⟩
  simp only [Loader.drain,Loader.rearm,List.getElem?_cons_succ] at get
  split at get
  · rename_i won
    cases k with
    | zero => cases get; exact ⟨won,by omega,rfl⟩
    | succ k =>
      rw [List.getElem?_cons_succ] at get
      obtain rfl := List.mem_singleton.mp (List.mem_of_getElem? get)
      exact (Query.Plain.endStep shape want).elim
  obtain rfl := List.mem_singleton.mp (List.mem_of_getElem? get)
  exact (Query.Plain.endStep shape want).elim

private theorem position {P : Combine.Path H t (Loader.resting c p f t) g 239}
    (ok : Combine.Checked P (Loader.resting c p f t).length)
    (mk : Query.Marked H t i z y) (pay : Query.Pays H x s e z y) :
    Soft.lead f t=(S.prog.env t).lane ∧ Combine.Point P i ((Loader.opening c p f t).length+9) ∧
      Query.Payment H e ∧ Query.count H e=1 ∧
      ∃ v, Soft.Link.Stage H t i 0 (shared t.2.1.val 8 8)
        (.rmw (.strong (.relaxed,.release) .cta) (.mb 1 49152) (some .ret) v) e := by
  obtain ⟨r,hr,want⟩ := mk.need
  obtain ⟨j,st,pt,get,shape⟩ := Combine.at_point P (ok.seen mk.ev) hr
    (by rintro rfl;simp [Query.Wanted] at want)
  obtain ⟨won,rfl,rfl⟩ := tail get shape want
  obtain ⟨v,rfl⟩ := shape
  rcases pay with ⟨rfl,n,tx,v',rfl⟩|⟨_,_,_,ev⟩
  · have hm := mk.own hr
    simp only [List.flatten_cons,List.flatten_nil,List.append_nil,List.mem_singleton,
      Ev.acc.injEq,Access.mk.injEq,Op.rmw.injEq,Upd.mb.injEq,true_and] at hm
    obtain ⟨fp,⟨rfl,rfl⟩,rfl⟩ := hm
    have cost : Query.count H e=1 := if_pos (show H.X.IsThread e from ⟨_,_,_,_,mk.ev⟩)
    refine ⟨won,pt,?_,cost,v',?_,?_⟩
    · rw [Query.Payment,Query.delta,cost,wv,rv,acc?,mk.ev];rfl
    · rw [← fp];exact mk.ev
    rw [hr];rfl
  obtain ⟨_,mem,_⟩ := mk.in_unit hr ev
  simp at mem

include F D in
private theorem origin (high : c.tickets c.batch ≤ x) (hs : s<2)
    (h : Low.Sender H x (8*s) e) :
    ∃ t : S.Thread, ∃ i z y, Loader.Editor S f x t ∧ Query.Marked H t i z y ∧ Query.Pays H x s e z y := by
  obtain ⟨t,i,z,y,rfl,mk,pay⟩ := Query.from_sender F hs h
  obtain ⟨_,P,ok⟩ := Matrix.Progress.Rest.path F D mk.ht mk.warp high
  have won := (position ok mk pay).1
  rw [Soft.lead,mk.warp] at won
  exact ⟨_,_,_,_,⟨mk.ht,rfl,mk.warp,won⟩,mk,pay⟩

include F D G R in
theorem idle_query (high : c.tickets c.batch ≤ x) (hs : s<2)
    (send : Low.Sender H x (8*s) e) : Valid H e := by
  obtain ⟨t,i,z,y,win,mk,pay⟩ := origin F D high hs send
  obtain ⟨_,P,ok⟩ := Matrix.Progress.Rest.path F D mk.ht mk.warp (high.trans_eq win.2.1.symm)
  obtain ⟨_,pt,paid,cost,_,st⟩ := position ok mk pay
  obtain ⟨z',obj,loc⟩ := word F D G R (by unfold Low.slot;omega) send
  have cap : (Low.site (8*s)).2=⟨1,by decide⟩ := by interval_cases s <;> rfl
  rw [cap] at obj
  have single : traffic H x (8*s)={e} := by
    ext w
    rw [traffic_iff,Finset.mem_singleton]
    refine ⟨?_,by rintro rfl;exact send⟩
    intro other
    obtain ⟨u,j,z'',y',elected,mark,post⟩ := origin F D high hs other
    obtain rfl := win.unique elected
    obtain ⟨_,pq,_,_,_,st'⟩ := position ok mark post
    obtain rfl := pt.same_index pq
    exact st'.same st
  refine initial send obj loc ?_ ?_ ?_
  · rw [single]; simpa using paid
  · rw [single];simp
  rw [single,Finset.sum_singleton,cost]

include F D G R U in
theorem query (hs : s<2) (send : Low.Sender H x (8*s) e) : Valid H e := by
  rcases lt_or_ge x (c.tickets c.batch) with live|idle
  · obtain ⟨t,i,z,y,rfl,mk,_⟩ := Query.from_sender F hs send
    obtain ⟨B,owner⟩ := Soft.live_block H live
    obtain ⟨l,hx,⟨L⟩⟩ := Loader.runner F D G R mk.ht owner
    rw [←hx] at send
    exact active_query L U hs send
  exact idle_query F D G R idle hs send

end Lachesis.FA4SplitContext.Tile.Input.Window
#print axioms Lachesis.FA4SplitContext.Tile.Input.Window.query
