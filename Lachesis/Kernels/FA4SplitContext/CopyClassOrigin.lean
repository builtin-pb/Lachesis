import Kernels.FA4SplitContext.CopyClassCheck
import Kernels.FA4SplitContext.CorrQueryBook

/-! # Recovering the warp of every update to a ring barrier -/
namespace Lachesis.FA4SplitContext.Tile.Loader
open Front Flow Exec Corr.Fix
open Dispatch (Location Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {t : S.Thread} {r : Record} {i x o n : Nat}
  {kind : AsyncOp} {e q : H.E} {tx : Int} {v : Val} {fp : List Location}

namespace Bank

def Payment (H : History c S p f a) (t : S.Thread) (i o : Nat) (e : H.E) :=
  (∃ n tx v, Soft.Link.Stage H t i 0 (shared t.2.1.val o 8)
    (.rmw (.strong (.relaxed,.release) .cta) (.mb n tx) (some .ret) v) e) ∨
  ∃ q kind n tx v, H.X.ev q=.own t (t,i) 0 (.issue kind) ∧
    H.X.ev e=.unit q (.signal (shared t.2.1.val o 8) (.mb n tx) v)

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

private theorem ordered (F : Frame H) (D : W15.Domains H) (G : W15.Setup H)
    (R : ∀ t : S.Thread, t.1.val=1 → Corr.Receipt H t)
    (ht : t.1.val=1) (warp : t.2.2.val/32=12)
    (ev : H.X.ev q = .own t (t,i) 0 (.issue kind))
    (hr : (H.runs t)[i]?=some r) (unit : r.unit≠[]) :
    Soft.lead f t=(S.prog.env t).lane ∧ Overlay.Bottom t.2.1.val r := by
  obtain ⟨xs,z,n,P,ok,path⟩ := Matrix.visible F D G R ht warp (Matrix.handles F _)
  obtain ⟨_,y,_,get,shape⟩ := Combine.at_point P (ok.checked.seen ev) hr
    (by rintro rfl; exact unit rfl)
  have mem := List.mem_of_getElem? get
  have site : ∃ b, Overlay.Site (S.prog.env t) (Soft.lead f t) t.2.1.val b y := by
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

end Bank

theorem all_regions (F : Frame H) (D : W15.Domains H) (G : W15.Setup H)
    (R : ∀ t : S.Thread, t.1.val=1 → Corr.Receipt H t)
    (lo : 16≤o) (hi : o<96) (_al : o%8=0)
    (sender : Low.Sender H x o e) :
    (32≤o ∧ o<64 ∧ ∃ t : S.Thread, ∃ i, t.1.val=1 ∧ t.2.1.val=x ∧ t.2.2.val/32=14 ∧
      Bank.Payment H t i o e) ∨
    ((o<32 ∨ 64≤o) ∧ ∃ t : S.Thread, ∃ i q v, t.1.val=1 ∧ t.2.1.val=x ∧ t.2.2.val/32=12 ∧
      Soft.Feed.UnitAt H t i (shared x o 8) v q e) := by
  rcases sender with ⟨t,i,n,tx,v,ht,rfl,_,st⟩|⟨_,t,i,q,n,tx,v,kind,ht,rfl,sig,ev,_⟩
  · obtain ⟨r,hr,hit⟩ := W15.Check.occurs st.event
    have quiet : ¬Seed.Quiet r := by
      obtain ⟨us,hu,mem⟩ := List.mem_flatten.mp hit
      have first : Output.atByte t.2.1.val o ∈ shared t.2.1.val o 8 :=
        List.mem_map.mpr ⟨0,by simp,rfl⟩
      intro good
      rcases good.2 us hu _ mem _ first with ⟨_,_,eq⟩|⟨_,_,_,_,eq⟩ <;>
        simp [Output.atByte] at eq
    obtain ⟨_,_,_,pc,kn,run,next⟩ := inspect F ht st.event hr quiet
    obtain ⟨loc,le,lt⟩ := ((Bank.test H ht).route ht pc kn run next).1 _ _ _ _ _ lo hi hit
    obtain ⟨l,h⟩ := Bool.and_eq_true_iff.mp loc
    exact .inl ⟨le,lt,t,i,ht,rfl,(atDispatch ht run pc kn).2 (Nat.ble_eq.mp l) (Nat.blt_eq.mp h),
      .inl ⟨n,tx,v,st⟩⟩
  obtain ⟨r,hr,hit⟩ := Bank.contents ev sig
  have quiet : ¬Seed.Quiet r := by intro h; simp [h.1] at hit
  obtain ⟨b,s,z,pc,kn,run,next⟩ := inspect F ht ev hr quiet
  rcases ((Bank.test H ht).route ht pc kn run next).2 _ _ _ _ _ lo hi hit with
    ⟨loc,le,lt⟩|⟨region,le,rfl,rfl,unit⟩
  · obtain ⟨l,h⟩ := Bool.and_eq_true_iff.mp loc
    exact .inl ⟨le,lt,t,i,ht,rfl,(atDispatch ht run pc kn).2 (Nat.ble_eq.mp l) (Nat.blt_eq.mp h),
      .inr ⟨q,kind,n,tx,v,ev,sig⟩⟩
  have start : body b.pc := by rw [pc]; rfl
  have small := Matrix.Gate.limit (syncAlong ht (syncSeed pc kn) start run).2 H ht next
  have allow := Overlay.onPath ht start (Visit.seed pc kn) (by rw [pc]; rfl) run small
  rw [region] at allow
  have warp : t.2.2.val/32=12 := Nat.beq_eq.mp allow
  obtain ⟨_,bottom⟩ := Bank.ordered F D G R ht warp ev hr (by rw [unit]; simp)
  obtain ⟨_,own,_⟩ := bottom _ hit t.2.1.val o (by omega)
    (List.mem_map.mpr ⟨0,by simp,rfl⟩)
  obtain ⟨_,j,eq,raw⟩ := H.own ev
  cases eq
  rw [ownAt,hr,Option.bind_some,own] at raw
  have same : kind=AsyncOp.commit := by
    cases j <;> simp at raw
    exact raw.symm
  subst kind
  refine .inr ⟨le,t,i,q,v,ht,rfl,warp,ev,sig,?_⟩
  rw [hr]
  cases r
  simp only [Option.some.injEq,StepOut.mk.injEq]
  exact ⟨own,unit⟩

theorem regions (F : Frame H) (D : W15.Domains H) (G : W15.Setup H)
    (R : ∀ t : S.Thread, t.1.val=1 → Corr.Receipt H t)
    (lo : 32≤o) (hi : o<96) (_al : o%8=0)
    (sender : Low.Sender H x o e) :
    (o<64 ∧ ∃ t : S.Thread, ∃ i, t.1.val=1 ∧ t.2.1.val=x ∧ t.2.2.val/32=14 ∧
      Bank.Payment H t i o e) ∨
    (64≤o ∧ ∃ t : S.Thread, ∃ i q v, t.1.val=1 ∧ t.2.1.val=x ∧ t.2.2.val/32=12 ∧
      Soft.Feed.UnitAt H t i (shared x o 8) v q e) := by
  rcases all_regions F D G R (by omega) hi _al sender with ⟨_,h⟩|⟨h,sig⟩
  · exact .inl h
  exact .inr ⟨by omega,sig⟩

end Lachesis.FA4SplitContext.Tile.Loader
#print axioms Lachesis.FA4SplitContext.Tile.Loader.regions
