import Kernels.FA4SplitContext.SoftFeedCheck
import Kernels.FA4SplitContext.CorrFeedPost

/-! # Every asynchronous posting here is the elected score commit -/
namespace Lachesis.FA4SplitContext.Soft.Feed
open Front Flow Tile Exec Corr.Fix
open Dispatch (Location Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {t : S.Thread} {r : Record} {i x u n : Nat}
  {w : Port} {kind : AsyncOp} {e q : H.E} {tx : Int} {v : Val} {fp : List Location}

private theorem contents (ev : H.X.ev q = .own t (t,i) 0 (.issue kind))
    (sig : H.X.ev e = .unit q (.signal fp (.mb n tx) v)) :
    ∃ r, (H.runs t)[i]?=some r ∧ Access.signal fp (.mb n tx) v ∈ r.unit.flatten := by
  obtain ⟨_,_,_,hn,_⟩ := H.graph
  obtain ⟨_,_,eq,named,_⟩ := Prog.own_name hn ev
  cases eq
  obtain ⟨_,_,_,_,r,⟨ls,y⟩,_,hr,hx,link,same⟩ := Prog.unit_name hn sig
  cases named.symm.trans link
  refine ⟨r,hr,?_⟩
  obtain ⟨st,hs,hj⟩ := Option.bind_eq_some_iff.mp hx
  have mem : (⟨ls,y⟩ : Access Location Nat .unit) ∈ r.unit.flatten := List.mem_flatten.mpr
    ⟨st,List.mem_of_getElem? hs,List.mem_of_getElem? hj⟩
  cases y <;> simp only [Access.signal,Op.mapR,Access.mk.injEq] at same
  all_goals try contradiction
  all_goals obtain ⟨rfl,h⟩ := same
  all_goals cases h
  exact mem

private theorem emitted (F : Frame H) (hu : u<2) (ht : t.1.val=1)
    (ev : H.X.ev q = .own t (t,i) 0 (.issue kind))
    (hr : (H.runs t)[i]?=some r)
    (hit : Access.signal (w.fp x u) (.mb n tx) v ∈ r.unit.flatten) :
    t.2.2.val/32=12 ∧ w=.score ∧ n=1 ∧ tx=0 ∧
      r.unit=[[.signal (w.fp x u) (.mb n tx) v]] := by
  have quiet : ¬Seed.Quiet r := by intro h; simp [h.1] at hit
  obtain ⟨b,s,z,pc,kn,run,next⟩ := inspect F ht ev hr quiet
  have low : 96≤w.base+8*u := by cases w <;> simp only [Port.base] <;> omega
  have high : w.base+8*u≤136 := by cases w <;> simp only [Port.base] <;> omega
  obtain ⟨region,lim,yes⟩ :=
    (Origin.test H ht).route ht pc kn run next x _ _ _ _ low high hit
  have start : body b.pc := by rw [pc]; rfl
  have small := Matrix.Gate.limit (syncAlong ht (syncSeed pc kn) start run).2 H ht next
  have allow := Overlay.onPath ht start (Visit.seed pc kn) (by rw [pc]; rfl) run small
  rw [region] at allow
  exact ⟨Nat.beq_eq.mp allow,by cases w <;> simp only [Port.base] at lim <;>
    first | rfl | omega,yes⟩

private theorem ordered (F : Frame H) (D : W15.Domains H) (G : W15.Setup H)
    (R : ∀ t : S.Thread, t.1.val=1 → Corr.Receipt H t)
    (ht : t.1.val=1) (warp : t.2.2.val/32=12)
    (ev : H.X.ev q = .own t (t,i) 0 (.issue kind))
    (hr : (H.runs t)[i]?=some r) (unit : r.unit≠[]) :
    lead f t=(S.prog.env t).lane ∧ Overlay.Bottom t.2.1.val r := by
  obtain ⟨xs,z,n,P,ok,path⟩ := Matrix.visible F D G R ht warp (Matrix.handles F _)
  obtain ⟨_,y,_,get,shape⟩ := Combine.at_point P (ok.checked.seen ev) hr
    (by rintro rfl; exact unit rfl)
  have mem := List.mem_of_getElem? get
  have site : ∃ b, Overlay.Site (S.prog.env t) (lead f t) t.2.1.val b y := by
    rcases path with ⟨_,rfl⟩ | ⟨b,_,_,_,rfl⟩
    · exact ⟨false,Overlay.resting (f:=f) y mem⟩
    obtain ⟨_,_,split,left,right,_⟩ := Overlay.parts c p f t b
    rw [split] at mem
    rcases List.mem_append.mp mem with hl|hr
    · exact ⟨false,left _ hl⟩
    exact ⟨true,right _ hr⟩
  obtain ⟨_,site⟩ := site
  have value := site shape unit
  exact ⟨value.1,value.2.2.2⟩

theorem producers (F : Frame H) (D : W15.Domains H) (G : W15.Setup H)
    (R : ∀ t : S.Thread, t.1.val=1 → Corr.Receipt H t) (C : Corr.Fix.Certified H)
    (hu : u<2) : Producers H x u := by
  constructor
  · rintro w e ⟨_,t,i,q,n,tx,v,kind,ht,rfl,sig,ev,_⟩
    obtain ⟨r,hr,hit⟩ := contents ev sig
    obtain ⟨warp,rfl,rfl,rfl,unit⟩ := emitted (w:=w) (x:=t.2.1.val) F hu ht ev hr hit
    obtain ⟨won,bottom⟩ := ordered F D G R ht warp ev hr (by rw [unit]; simp)
    obtain ⟨_,own,_⟩ := bottom _ hit t.2.1.val (96+8*u) (by omega)
      (List.mem_map.mpr ⟨0,by simp,rfl⟩)
    obtain ⟨_,j,eq,raw⟩ := H.own ev
    cases eq
    rw [ownAt,hr,Option.bind_some,own] at raw
    have same : kind=AsyncOp.commit := by
      cases j <;> simp at raw
      exact raw.symm
    subst kind
    refine ⟨rfl,_,t,i,v,q,⟨ht,rfl,warp⟩,won,rfl,ev,sig,?_⟩
    rw [hr]
    cases r
    simp only [Option.some.injEq,StepOut.mk.injEq]
    exact ⟨own,unit⟩
  intro w t i n tx v e ht hx raised st
  exact corr_post (w:=w) F C hu ht hx raised st

end Lachesis.FA4SplitContext.Soft.Feed
#print axioms Lachesis.FA4SplitContext.Soft.Feed.producers
