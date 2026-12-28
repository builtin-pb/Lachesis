import Kernels.FA4SplitContext.InitSites
import Kernels.FA4SplitContext.W15Adjust
import Kernels.FA4SplitContext.W15CountRank

/-! # The only waits through the two CTA barriers are warp and CTA meetings -/
namespace Lachesis.FA4SplitContext.Tile.Start
open Front Flow Prepare
open Dispatch (Location Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {t u : S.Thread}
  {H : History c S p f a} {i j k l m n w pc : Nat} {r : Record} {x : Entry Location} {z : State}
  {P : SetupPath H t z}


inductive Site (t : S.Thread) : Entry Location → Prop where
  | load {fp : List Location} {v pc : Nat} : Site t (read pc fp v)
  | twin {fp fp' : List Location} {v v' pc : Nat} : Site t (twins pc fp fp' v v')
  | sync {pc : Nat} {v : Nat → Nat} : Site t (exchange (S.prog.env t) pc v)
  | cta {pc : Nat} (place : pc = 161 ∨ pc = 177) : Site t (barrier (S.prog.env t) pc)
  | first : Site t Tile.start
  | fence {pc : Nat} : Site t (initFence pc)
  | init {pc : Nat} {ls : List Location} {cap : MbCount} : Site t (fresh pc ls cap)
  | cut : Site t cutoff

theorem site (hx : x ∈ startup c f t w ++ [cutoff]) : Site t x := by
  have all : ∀ y ∈ startup c f t w ++ [cutoff], Site t y := by
    simp only [startup,firstSteps,Tile.arguments,broadcasts,initWork,stageInputs,stageOutputs,
      stageCorrections,stageMail,joinInit]
    split_ifs <;> simp only [List.forall_mem_cons,List.forall_mem_append,List.not_mem_nil,
      false_implies,implies_true,Site.load,Site.twin,Site.sync,Site.cta (.inl rfl),Site.cta (.inr rfl),
      Site.init,Site.first,Site.fence,Site.cut,and_true,true_and]
  exact all x hx

theorem head_site (ht : t.1.val=1) (H : History c S p f a)
    (hx : (startup c f t w)[j]? = some x) (one : x.meets = 1) :
    x.pc = (setupTable w).site (meetings ((startup c f t w).take j)) := by
  let m := meetings ((startup c f t w).take j)
  let v : Told := ⟨fun _ => .num 0,fun _ _ => .num 0,fun _ => none⟩
  let E := S.prog.env t
  have info := (setup_script H ht w).locate hx
  rw [Nat.zero_add] at info
  have class_ := site (List.mem_append_left [cutoff] (List.mem_of_getElem? hx))
  cases class_ with
  | sync =>
    rename_i pc values
    let s : State := {E.start with pc := pc, meets := m}
    have shape : (exchange E pc values).shape m ⟨syncEvs E s full (values E.lane) false v, []⟩ :=
      ⟨s,v,rfl,rfl,.inl rfl⟩
    obtain ⟨_,first,_⟩ := info.report (by omega) shape
    simp only [syncEvs,meetEv,s,List.getElem?_cons_zero,Option.bind_some,Option.some.injEq,
      Ev.meet.injEq] at first
    exact congrArg Offer.site first.2.1
  | cta =>
    rename_i pc here
    let s : State := {E.start with pc := pc, meets := m}
    have shape : (barrier E pc).shape m ⟨syncEvs E s full 0 false v ++
        barEvs (E.bar 0) (0,none) 0 E.ctaSize 1 true (v.own 2) (v.own 3), []⟩ :=
      ⟨s,v,rfl,rfl,.inl rfl⟩
    obtain ⟨_,first,_⟩ := info.report (by omega) shape
    simp only [syncEvs,List.cons_append,meetEv,s,List.getElem?_cons_zero,Option.bind_some,
      Option.some.injEq,Ev.meet.injEq] at first
    exact congrArg Offer.site first.2.1
  | _ => contradiction

theorem peer_meeting (H : History c S p f a) (ht : t.1.val = 1) (hu : u.1.val = 1)
    (hx : (startup c f t w)[j]? = some x) (one : x.meets = 1) :
    ∃ i y, (startup c f u w)[i]? = some y ∧ y.meets = 1 ∧
      x.pc = y.pc ∧ meetings ((startup c f u w).take i) = meetings ((startup c f t w).take j) := by
  have upper := (setup_script H ht w).limit hx
  have total := (setup_script H hu w).total
  have units : ∀ y ∈ startup c f u w, y.meets ≤ 1 := by
    intro y hy
    obtain ⟨a,ha⟩ := List.mem_iff_getElem?.mp hy
    exact ((setup_script H hu w).locate ha).one
  obtain ⟨i,y,hy,h,one'⟩ := W15.ordinal units
    (show meetings ((startup c f t w).take j) < meetings (startup c f u w) by omega)
  exact ⟨i,y,hy,one',by rw [head_site ht H hx one,head_site hu H hy one',h],h⟩

end Lachesis.FA4SplitContext.Tile.Start
#print axioms Lachesis.FA4SplitContext.Tile.Start.peer_meeting
