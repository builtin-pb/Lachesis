import Kernels.FA4Backward.Main.LoadReadStage

/-! # Every spill and reduction is framed by counted barriers -/

namespace Lachesis.Backward.Main.Final
open Front Setup Script

set_option maxRecDepth 14500
set_option maxHeartbeats 900000

variable {S : Launches} {D : Setup S} {t : S.Thread} {s i j k g n pc : Nat}
    {x : Grad} {f l : List Act} {a : Act}

def headAt (D : Setup S) (t : S.Thread) (x : Grad) (s : Nat) :=
  (Load.statBook D t).baseAt (work D t)+atBurst D t x s

def leftAt (D : Setup S) (t : S.Thread) (x : Grad) (s : Nat) :=
  headAt D t x s + 10

def rightAt (D : Setup S) (t : S.Thread) (x : Grad) (s : Nat) :=
  leftAt D t x s + 2 + (issue D t (sendPC x s) x s).length

def inFront (D : Setup S) (t : S.Thread) (x : Grad) (s : Nat) :=
  (Load.statBook D t).pre ++ (Load.statBook D t).page (work D t) ++ stage D t x s

theorem front_width (D : Setup S) (t : S.Thread) (x : Grad) (s : Nat) :
    (inFront D t x s).length = headAt D t x s := by
  rw [inFront,List.length_append,List.length_append,stage_length] <;> rfl

theorem frame (D : Setup S) (hw : 4 ≤ warp t ∧ warp t < 12) (hx : x ≠ .q) (hs : s < 2) :
    ∃ a b r, Main.actions D t = inFront D t x s ++ burst t (loadPC x s) x s ++
      syncActs t a ++ issue D t (sendPC x s) x s ++ (if s = 0 then syncActs t b else finishStrip t b) ++ r := by
  obtain ⟨a,b,r,eq⟩ := segment D t hx hs
  have full : Main.actions D t = (Load.statBook D t).pre ++
      (Load.statBook D t).page (work D t) ++ program D t := by
    simp only [Main.actions,role,ite_eq_right (not_lt.mpr hw.1),ite_eq_left hw.2,Compute.program,
      Load.statBook,Load.Book.page,Load.lead,Compute.iterations,List.append_assoc,
      List.cons_append,List.nil_append]
  exact ⟨a,b,r,by simp only [full,eq,inFront,List.append_assoc]⟩

structure Gate (D : Setup S) (t : S.Thread) (i m : Nat) : Prop where
  proxy : (Main.actions D t)[i]? = some (fixed Final.proxy)
  tag : Named.Tag D t (bid t) (i+1) true
  phase : Named.phase D t (bid t) (i+1) = m

theorem Gate.of_split {m : Nat}
    (cut : Main.actions D t = f ++ syncActs t pc ++ l)
    (len : f.length = i)
    (count : (f.filterMap (gateMark t)).length = m) :
    Gate D t i m := by
  have eq : Main.actions D t =
      f ++ [fixed Final.proxy] ++ [Act.barrier t pc (bid t) 128 true] ++ l := by
    rw [cut]; simp only [syncActs,List.append_assoc] <;> rfl
  have rank : (f ++ [fixed Final.proxy]).length = i+1 := by
    simp only [List.length_append,len,List.length_cons,List.length_nil]
  have hit : (Main.actions D t)[i+1]? = some (Act.barrier t pc (bid t) 128 true) := by
    rw [eq,←rank,List.append_assoc,List.getElem?_append_right le_rfl,Nat.sub_self]
    <;> rfl
  refine ⟨?_,⟨nofun,pc,by rw [(seat_size t).1]; exact hit⟩,?_⟩
  · rw [cut,←len,List.append_assoc,List.getElem?_append_right le_rfl,Nat.sub_self] <;> rfl
  rw [gatePhase D t (List.getElem?_eq_some_iff.mp hit).1.le,eq,←rank,List.append_assoc,
    List.take_left,List.filterMap_append]
  have unmarked : [fixed Final.proxy].filterMap (gateMark t) = [] := by
    simp only [fixed,List.filterMap_cons,List.filterMap_nil,gateMark_local] <;> rfl
  rw [unmarked,List.append_nil,count]

theorem left_gate (D : Setup S) (hw : 4 ≤ warp t ∧ warp t < 12) (hx : x ≠ .q) (hs : s < 2) :
    Gate D t (leftAt D t x s) (stageRound x s) := by
  obtain ⟨a,b,r,cut⟩ := frame D hw hx hs
  rw [List.append_assoc _ ((if s = 0 then syncActs t b else finishStrip t b)),List.append_assoc _ (issue D t (sendPC x s) x s)] at cut
  apply Gate.of_split cut
  · rw [List.length_append,front_width,burst_length _ _ _ hs] <;> rfl
  simp only [inFront,List.filterMap_append,burst_free,pre_no_mark,stages_no_mark,
    List.nil_append,List.append_nil,stage_marks D t x hs]

theorem right_gate (D : Setup S) (hw : 4 ≤ warp t ∧ warp t < 12) (hx : x ≠ .q) :
    Gate D t (rightAt D t x 0) (stageRound x 0+1) := by
  have hs : 0 < 2 := by decide
  obtain ⟨a,b,r,cut⟩ := frame D hw hx hs
  rw [ite_eq_left rfl] at cut
  apply Gate.of_split cut
  · simp only [List.length_append,front_width,burst_length _ _ _ hs] <;> rfl
  simp only [inFront,List.filterMap_append,burst_free,pre_no_mark,stages_no_mark,issue_free,
    sync_marks,List.nil_append,List.append_nil,List.length_append,stage_marks D t x hs] <;> rfl

theorem before_next (D : Setup S) (t : S.Thread) (hx : x ≠ .q) :
    rightAt D t x 0 + 2 = headAt D t x 1 := by
  have vv : (burst t 2769 .v 0).length = 10 := burst_length _ _ _ (by decide : 0 < 2)
  have kk : (burst t 2828 .k 0).length = 10 := burst_length _ _ _ (by decide : 0 < 2)
  have w (p : Nat) : (syncActs t p).length = 2 := rfl
  unfold rightAt leftAt headAt atBurst sendPC
  dsimp only
  rcases (show x = .v ∨ x = .k by cases x <;> simp_all) with rfl|rfl
  all_goals simp only [v0,k0,List.length_append,vv,kk,w,Nat.one_ne_zero,reduceCtorEq,↓reduceIte] <;> omega

end Lachesis.Backward.Main.Final
#print axioms Lachesis.Backward.Main.Final.right_gate
