import Kernels.FA4SplitContext.SoftTable
import Kernels.FA4SplitContext.SoftTensorRule
import Kernels.FA4SplitContext.CorrData

/-! # The checks attached to observed data -/

namespace Lachesis.FA4SplitContext
open Front Flow Prepare Tile
open Dispatch (Location Record)
open Corr.Fix (Block)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {t : S.Thread} {H : History c S p f a}
  {m j n u pc q : Nat} {z : State} {xs : List (Entry Location)} {K : W15.Table}

namespace Prepare.Rule
variable {P : Combine.Path H t xs z n} {fp : List Location}

theorem flag {odd : Bool} : Rule P K m j (Tile.observe pc fp odd) := by
  refine .plain ?_ (fun _ _ _ _ _ _ => trivial)
  rintro _ ⟨_,_,rfl⟩; simp

theorem signal : Rule P K m j (Tile.release pc fp q) := by
  refine .plain ?_ (fun _ _ _ _ _ _ => trivial)
  rintro _ ⟨_,rfl⟩; simp

theorem fence {op} : Rule P K m j (fenceAt pc op) := by
  refine .plain ?_ (fun _ _ _ _ _ _ => trivial)
  rintro _ rfl; simp

theorem leave : Rule P K m j Tile.leave := by
  refine .plain ?_ (fun _ _ _ _ _ _ => trivial)
  rintro _ rfl; simp

end Prepare.Rule
namespace Soft
variable {B : Block c} {P : Combine.Path H t (trace p f t B (actual H t B)) z n}

theorem consume (N : Numeric H) (U : H.Units) (hj : j < size B) (hu : u < 2)
    (site : K.site m = sourcePC j u)
    (arg : K.value m = fun _ => addr t.2.2.val (32*u)) :
    Rule P K m (atBlock p f t B j + sourceIndex j u)
      (retrieve t (actual H t B) j (sourcePC j u) u) := by
  refine .readTensor site arg ?_
  intro i r point hr shape vis ag us mem d hd
  have small : d < 32 := by simpa [rowCells] using hd
  rw [actual_load hj hu point hr shape small]
  exact read_tensor_words N U hr shape vis ag us mem d hd

theorem publish (hj : j < size B) (hu : u < 2)
    (site : K.site m = storePC j u)
    (arg : K.value m = fun _ => addr t.2.2.val (32+16*u)) :
    Rule P K m (atBlock p f t B j + storeIndex u)
      (place t (actual H t B) j (storePC j u) u) := by
  refine .tensor .tcSt site arg ?_ ?_
  · rintro _ ⟨_,_,sh⟩; exact ⟨_,_,sh⟩
  intro i r point hr shape vis ok
  exact ⟨⟨ok,fun _ _ => trivial⟩,store_match hj hu point hr shape⟩

theorem scale_rule (hj : j+1 < size B) :
    Rule P K m (atBlock p f t B (j+1)+4) (correction t (actual H t B) j) := by
  refine .plain ?_ fun _ _ point hr shape _ => actual_correction hj point hr shape
  rintro _ ⟨_,_,_,rfl⟩; simp

theorem total_rule (pos : 0 < size B) :
    Rule P K m (atBlock p f t B (size B))
      (scalar 3305 (laneWord t 316) (fun _ => True) (some (actual H t B).total)) := by
  refine .plain ?_ fun _ _ point hr shape _ => actual_total pos point hr shape
  rintro _ ⟨_,_,_,rfl⟩; simp

theorem top_rule :
    Rule P K m q (scalar 3306 (laneWord t 1340) (reported B (actual H t B)) none) := by
  refine .plain ?_ ?_
  · rintro _ ⟨_,_,_,rfl⟩; simp
  intro i r _ _ _ _ y eq
  cases eq

end Soft
end Lachesis.FA4SplitContext
