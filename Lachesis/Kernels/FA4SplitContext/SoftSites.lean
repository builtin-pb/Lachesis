import Kernels.FA4SplitContext.SoftPositions

/-! # Producer and consumer slots of a single row -/

namespace Lachesis.FA4SplitContext.Soft
open Front Flow Prepare Tile
open Dispatch (Location)
open Corr.Fix (Block)

variable {c : FA4SplitContext.Call} {S : Launches} {p f : Launched} {t : S.Thread}
  {B : Block c} {D : Transcript} {j u : Nat}

def sourceIndex (j u : Nat) := (if j = 0 then 3 else 2)+u
def sourcePC (j u : Nat) := if j = 0 then 2407+2*u else 2967+18*u
def storeIndex (u : Nat) := 8+4*u
def storePC (j u : Nat) := (if j = 0 then 2870 else 3207)+13*u

theorem loaded (hj : j < size B) (hu : u < 2) :
    (trace p f t B D)[atBlock p f t B j + sourceIndex j u]? =
      some (retrieve t D j (sourcePC j u) u) := by
  apply in_turn hj
  cases j <;> interval_cases u <;> rfl

theorem written (hj : j < size B) (hu : u < 2) :
    (trace p f t B D)[atBlock p f t B j + storeIndex u]? =
      some (place t D j (storePC j u) u) := by
  apply in_turn hj
  cases j <;> interval_cases u <;> rfl

theorem corrected (hj : j+1 < size B) :
    (trace p f t B D)[atBlock p f t B (j+1) + 4]? = some (correction t D j) :=
  in_turn hj rfl

theorem denominator (pos : 0 < size B) :
    (trace p f t B D)[atBlock p f t B (size B)]? =
      some (scalar 3305 (laneWord t 316) (fun _ => True) (some D.total)) :=
  in_report (k:=0) pos rfl

theorem reference (pos : 0 < size B) :
    (trace p f t B D)[atBlock p f t B (size B)+1]? =
      some (scalar 3306 (laneWord t 1340) (reported B D) none) :=
  in_report pos rfl

theorem read_open (pos : 0 < size B) :
    (trace p f t B D)[atBlock p f t B 0]? = some (readFlag t 2403 208 1) :=
  in_turn (k:=0) pos rfl

theorem read_input (hj : j < size B) :
    (trace p f t B D)[atBlock p f t B j + (if j = 0 then 1 else 0)]? =
      some (readFlag t (if j = 0 then 2405 else 2965) 96 j) := by
  apply in_turn hj
  cases j with
  | zero => rfl
  | succ j =>
    change some (readFlag t 2965 96 (0+j+1)) = _
    rw [Nat.zero_add,if_neg (by omega)]

theorem lower_signal (hj : j < size B) :
    (trace p f t B D)[atBlock p f t B j+11]? =
      some (release (if j = 0 then 2874 else 3211) (event t 112)) := by
  apply in_turn hj
  cases j <;> rfl

theorem upper_signal (hj : j < size B) (won : lead f t = (S.prog.env t).lane) :
    (trace p f t B D)[atBlock p f t B j+17]? =
      some (release (if j = 0 then 2891 else 3228) (event t 128)) := by
  apply in_turn hj
  cases j <;> simp only [turn,openBlock,moreBlock,stores,give,if_pos won] <;> rfl

theorem correction_gate (hj : j < size B) :
    (trace p f t B D)[atBlock p f t B j+6]? =
      some (arrive64 t (if j = 0 then 2648 else 3017)) := by
  apply in_turn hj
  cases j <;> rfl

theorem final_gate (pos : 0 < size B) :
    (trace p f t B D)[atBlock p f t B (size B)+2]? = some (arrive64 t 3307) :=
  in_report pos rfl

theorem read_scale (hj : j < size B) :
    (trace p f t B D)[atBlock p f t B j+(width f t-1)]? =
      some (readFlag t (if j = 0 then 2893 else 3229) 208 j) := by
  apply in_turn hj
  cases j <;> by_cases won : lead f t = (S.prog.env t).lane <;>
    simp only [turn,openBlock,moreBlock,stores,give,width,won,↓reduceIte,Nat.zero_add] <;> rfl

end Lachesis.FA4SplitContext.Soft
