import Kernels.FA4Backward.Main.LoadReadTurnGate

/-! # The four repeated segments of the dK and dV epilogue -/

namespace Lachesis.Backward.Main.Final
open Front Setup Script

set_option maxRecDepth 14500
set_option maxHeartbeats 900000

variable {S : Launches} {D : Setup S} {t : S.Thread} {s i j k g n pc : Nat}
    {x : Grad} {f l : List Act} {a : Act}

def stage (D : Setup S) (t : S.Thread) (x : Grad) (s : Nat) :=
  let a := opening D t
  let b := a ++ burst t 2769 .v 0 ++ v0 D t
  let c := b ++ burst t 2800 .v 1 ++ v1 D t
  let d := c ++ burst t 2828 .k 0 ++ k0 D t
  if x = .v then if s = 0 then a else b else if s = 0 then c else d

def loadPC (x : Grad) (s : Nat) :=
  if x = .v then if s = 0 then 2769 else 2800 else if s = 0 then 2828 else 2852

def sendPC (x : Grad) (s : Nat) :=
  if x = .v then if s = 0 then 2786 else 2813 else if s = 0 then 2841 else 2865

theorem stage_length (D : Setup S) (t : S.Thread) (x : Grad) (s : Nat) :
    (stage D t x s).length = atBurst D t x s := by
  unfold stage atBurst
  dsimp only
  split_ifs <;> simp only [List.length_append]

theorem segment (D : Setup S) (t : S.Thread) (hx : x ≠ .q) (hs : s < 2) :
    ∃ a b r, program D t = stage D t x s ++
      (burst t (loadPC x s) x s ++ syncActs t a ++ issue D t (sendPC x s) x s ++
        (if s = 0 then syncActs t b else finishStrip t b)) ++ r := by
  have xs : x = .v ∨ x = .k := by cases x <;> simp_all
  rcases xs with rfl | rfl <;> rcases (show s = 0 ∨ s = 1 by omega) with rfl|rfl
  · refine ⟨2784,2799,burst t 2800 .v 1 ++ v1 D t ++ burst t 2828 .k 0 ++ k0 D t ++
      burst t 2852 .k 1 ++ k1 D t ++ [fixed exitRecord],?_⟩
    simp only [program,path,stage,v0,loadPC,sendPC,↓reduceIte,List.append_assoc]
  · refine ⟨2811,2819,ready t 120 ++ burst t 2828 .k 0 ++ k0 D t ++ burst t 2852 .k 1 ++
      k1 D t ++ [fixed exitRecord],?_⟩
    simp only [program,path,stage,v1,loadPC,sendPC,Nat.one_ne_zero,↓reduceIte,List.append_assoc]
  · refine ⟨2839,2851,burst t 2852 .k 1 ++ k1 D t ++ [fixed exitRecord],?_⟩
    simp only [program,path,stage,k0,loadPC,sendPC,reduceCtorEq,↓reduceIte,List.append_assoc]
  refine ⟨2863,2873,[fixed before] ++ [arrive t] ++ [fixed exitRecord],?_⟩
  simp only [program,path,stage,k1,loadPC,sendPC,reduceCtorEq,Nat.one_ne_zero,
    ↓reduceIte,List.append_assoc]

theorem burst_length (t : S.Thread) (pc : Nat) (x : Grad) (_hs : s < 2) :
    (burst t pc x s).length = 10 := by rfl

theorem burst_free (t : S.Thread) (pc : Nat) (x : Grad) (s : Nat) :
    (burst t pc x s).filterMap (gateMark t) = [] := by
  have tasks : (writes t x).filterMap (gateMark t) = [] := by
    apply List.filterMap_eq_nil_iff.mpr
    intro a ha
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp ha
    exact gateMark_local
  have ld := gateMark_load t pc (column t x s) (by unfold column; split <;> omega)
  unfold burst
  simp only [List.filterMap_cons,tasks,ld,Act.tcWait,together,gateMark_zero] <;> rfl

theorem issue_free (D : Setup S) (t : S.Thread) (pc : Nat) (x : Grad) (s : Nat) :
    (issue D t pc x s).filterMap (gateMark t) = [] := by
  have chosen : (picked D t pc [reduce D t x s]).filterMap (gateMark t) = [] := by
    apply gateMark_pick
    rw [List.filterMap_cons,show gateMark t (reduce D t x s) = none from gateMark_local]
    rfl
  unfold issue
  apply gateMark_skip
  split
  · simp only [List.filterMap_append,chosen,List.filterMap_cons,List.filterMap_nil,
      fixed,gateMark_local] <;> rfl
  exact chosen

theorem sync_marks (t : S.Thread) (pc : Nat) :
    (syncActs t pc).filterMap (gateMark t) = [()] := by
  simp only [syncActs,List.filterMap_cons,List.filterMap_nil,fixed,gateMark_local,gateMark_bar] <;> rfl

theorem finish_marks (t : S.Thread) (pc : Nat) :
    (finishStrip t pc).filterMap (gateMark t) = [()] := by
  simp only [finishStrip,List.filterMap_cons,List.filterMap_nil,gateMark_bar,
    Act.warpBarrier,together,gateMark_zero] <;> rfl

theorem opening_free (D : Setup S) (t : S.Thread) :
    (opening D t).filterMap (gateMark t) = [] := by
  unfold opening
  rw [List.filterMap_append,show (release D t).filterMap (gateMark t) = [] by
    apply gateMark_pick
    simp only [List.filterMap_cons,List.filterMap_nil,Act.signal,gateMark_local] <;> rfl]
  simp only [ready,gate,↓reduceIte,List.filterMap_append,List.filterMap_cons,List.filterMap_nil,fixed,Act.poll,gateMark_local] <;> rfl

def stageRound (x : Grad) (s : Nat) := (if x = .v then 0 else 4)+2*s

theorem stage_marks (D : Setup S) (t : S.Thread) (x : Grad) (hs : s < 2) :
    ((stage D t x s).filterMap (gateMark t)).length = stageRound x s := by
  have tail : (ready t 120).filterMap (gateMark t) = [] := by
    simp only [ready,gate,↓reduceIte,List.filterMap_append,List.filterMap_cons,List.filterMap_nil,fixed,Act.poll,gateMark_local] <;> rfl
  unfold stage stageRound
  dsimp only
  rcases (show s=0 ∨ s=1 by omega) with rfl|rfl <;> simp only [Nat.one_ne_zero,↓reduceIte] <;> split_ifs
  all_goals simp only [v0,v1,k0,List.filterMap_append,burst_free,issue_free,opening_free,sync_marks,finish_marks,tail] <;> rfl

end Lachesis.Backward.Main.Final
#print axioms Lachesis.Backward.Main.Final.stage_marks
