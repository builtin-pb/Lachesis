import Kernels.FA4Backward.Main.ReduceStrips
import Kernels.FA4Backward.Main.LoadStep

/-! # Warp rendezvous of a dQ strip

All lanes of warp zero reach the copy election, including lanes that
commit an empty group. Each strip also has two barriers on all four
warps. Tensor memory addresses are uniform within each of these warps.
-/

namespace Lachesis.Backward.Main.Reduce
open Front Setup Script Warp

set_option maxHeartbeats 250000
set_option maxRecDepth 16384

variable {S : Launches} {t u : S.Thread}

private theorem issued (D : Setup S) (t : S.Thread) (i j : Nat) :
    (issueActs D t i j).filterMap point =
      if warp t = 0 then [.check (testPC j+1) 0] else [] := by
  unfold issueActs gate
  by_cases hw : warp t = 0
  · rw [ite_eq_left hw,ite_eq_left hw]
    unfold picked gate
    split <;> rfl
  rw [ite_eq_right hw,ite_eq_right hw]
  rfl

private theorem strip_points (D : Setup S) (t : S.Thread) (i j : Nat) :
    (strip D t i j).filterMap point =
      [.check (site j+7) 4] ++
        (if warp t = 0 then [.check (testPC j+1) 0] else []) ++ [.check (barPC j) 4] := by
  have head : (writes4 t j).filterMap point = [.check (site j+7) 4] := rfl
  have tail : [arrive4 t (barPC j)].filterMap point = [.check (barPC j) 4] := rfl
  rw [strip,List.filterMap_append,List.filterMap_append,head,issued,tail]

theorem strip_agree (D : Setup S) (e : SameWarp t u) (i j : Nat) :
    (strip D t i j).filterMap point = (strip D u i j).filterMap point := by
  rw [strip_points D t,strip_points D u,e.2.2]

private theorem released (D : Setup S) (t : S.Thread) :
    (retire D t).filterMap point = [.check 2974 0,.check 2976 0,.check 2979 0] := by
  unfold retire picked gate
  split <;> rfl

private theorem read_points (t : S.Thread) (i : Nat) :
    (loadActs t i).filterMap point = [.check 2940 (address t 64),.check 2957 (address t 96)] :=
  rfl

theorem retire_agree (D : Setup S) (e : SameWarp t u) (i : Nat) :
    (loadActs t i ++ retire D t).filterMap point =
      (loadActs u i ++ retire D u).filterMap point := by
  rw [List.filterMap_append,List.filterMap_append,read_points t,read_points u,
    released D t,released D u]
  unfold address
  rw [e.2.2]

theorem list_agree {f g : Nat → List Act}
    (eq : ∀ i, (f i).filterMap point = (g i).filterMap point) (js : List Nat) :
    (js.flatMap f).filterMap point = (js.flatMap g).filterMap point := by
  induction js with
  | nil => rfl
  | cons j js ih =>
    rw [List.flatMap_cons,List.flatMap_cons]
    exact Load.both (eq j) ih

end Lachesis.Backward.Main.Reduce
#print axioms Lachesis.Backward.Main.Reduce.strip_agree
#print axioms Lachesis.Backward.Main.Reduce.retire_agree
