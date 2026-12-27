import Kernels.GatedDelta.InitFirst
import Kernels.GatedDelta.Startup
import Kernels.GatedDelta.Bars
import Kernels.GatedDelta.Project

/-! # All threads at the initialization barrier -/

namespace Lachesis.GatedDelta
open Front Flow

variable {k : KLaunch} {d : KDecoded} {t : Thread k} {q : Tree} {n : Nat} {ops : List MbOp}

def initialMeetings (t : Thread k) := if wp t = 0 then 35 else 3

def ready (t : Thread k) := seeded t ++ common t

def Tree.publish (t : Thread k) (q : Tree) : Tree :=
  let endInit := fence (.restricted .mbarInit) (bar t 356 .start q)
  if wp t = 0 then Tree.initialize t (decide (elected t)) endInit else endInit

def Tree.prologue (t : Thread k) (q : Tree) : Tree :=
  arguments k (identify t (publish t q))

theorem Walk.publish (h : Setup k d)
    (cont : Walk (env k d t) n 357 (initialMeetings t+1) (ready t) q) :
    Walk (env k d t) (n+257) 100 3 (common t) (Tree.publish t q) := by
  have endInit := Walk.fence h (pc := 355) rfl rfl (Walk.bar h (x := .start) rfl rfl cont)
  let b : Regs := (common t).drop 3
  have low : (firstRegs t ++ b).all (fun z => z.1 < 124) = true := rfl
  unfold Tree.publish
  by_cases zero : wp t = 0
  · rw [ite_eq_left zero]
    rw [show initialMeetings t = 3+32 from ite_eq_left zero] at endInit
    by_cases win : elected t
    · rw [decide_eq_true win]
      exact leading h zero win low endInit
    · rw [decide_eq_false win]
      exact Go.mono (following (n := n+2) h zero win low endInit) (by omega)
  · rw [ite_eq_right zero]
    rw [show initialMeetings t = 3 from ite_eq_right zero] at endInit
    exact Go.mono (otherInit (n := n+2) h zero low endInit) (by omega)

/-- The worst case reaches the fence via all 70 initializers. -/
theorem Walk.prologue (h : Setup k d)
    (cont : Walk (env k d t) n 357 (initialMeetings t+1) (ready t) q) :
    Tree.Follows (env k d t) (n+357) (env k d t).start (Tree.prologue t q) :=
  Walk.entry h (Walk.identify h (Walk.publish h cont)) _ (h.start t)

namespace Tree.Projects

theorem silent {a : Action} (hs : a.tick = none) (pr : Projects q ops) :
    Projects (.ask a (fun _ _ => q)) ops := by
  have h := Projects.ask (a := a) (next := fun _ _ => q) (fun _ _ _ => pr)
  rw [hs] at h
  exact h

theorem fields (i len : Nat) (pr : Projects q ops) : Projects (Tree.fields k i len q) ops := by
  unfold Tree.fields
  induction (argumentFields.drop i).take len with
  | nil => exact pr
  | cons x xs ih =>
    obtain ⟨i,o,w,n⟩ := x
    exact silent rfl ih

theorem bank (x : Channel) (back : Bool) (pc : Nat) (lead : Bool) (pr : Projects q ops) :
    Projects (Tree.bank t x back pc lead q) ops := by
  apply silent rfl
  cases lead
  · exact pr
  · simp only [↓reduceIte]
    induction banks x back with
    | nil => exact pr
    | cons w xs ih => exact silent rfl ih

theorem initialized (lead : Bool) (pr : Projects q ops) :
    Projects (Tree.initialize t lead q) ops := by
  unfold Tree.initialize
  induction Site.initializers with
  | nil => exact pr
  | cons x xs ih =>
    obtain ⟨x,a,b⟩ := x
    exact bank x false a lead (bank x true b lead ih)

theorem prologue (pr : Projects q ops) : Projects (Tree.prologue t q) ops := by
  refine fields 0 argumentFields.length ?_
  unfold Tree.identify
  refine silent rfl (silent rfl (silent rfl ?_))
  unfold Tree.publish
  dsimp only
  split
  · exact initialized _ (silent rfl (silent rfl pr))
  · exact silent rfl (silent rfl pr)

end Tree.Projects
end Lachesis.GatedDelta
#print axioms Lachesis.GatedDelta.Walk.prologue
#print axioms Lachesis.GatedDelta.Tree.Projects.prologue
