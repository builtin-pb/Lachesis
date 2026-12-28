import Kernels.FA4SplitContext.CopyBounds
import Proofs.Kit.Copy

/-! # The copy, source, destination and zero-fill footprints -/
namespace Lachesis.FA4SplitContext.Tile.Strip
open Front
open FA4Causal (split_from split_none split_some)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {x : Buffer} {n row col h off : Nat}

def active (x : Buffer) (n row : Nat) := (indices x).filter (inside n row)
def padding (x : Buffer) (n row : Nat) := (indices x).filter fun i => !inside n row i

def sources (c : FA4SplitContext.Call) (k : KLaunch) (x : Buffer) (n col row h : Nat) :=
  (active x n row).map (fromByte c k x col row h)
def written (cta : Nat) (x : Buffer) (n row off : Nat) :=
  (active x n row).map (toByte cta off)
def zeroed (cta : Nat) (x : Buffer) (n row off : Nat) :=
  (padding x n row).map (toByte cta off)

variable (R : Region c x n col row h off) (H : History c S p f a) (ht : t.1.val = 1)

private theorem expand :
    pair c x n col row h (1024+off) = fun i =>
      (if inside n row i then some (src c x col row h i) else none, dst (1024+off) i) := by
  funext i
  simp only [pair,inside,decide_eq_true_eq,src,dst]

include R H ht
theorem Region.source :
    (((indices x).map (pair c x n col row h (1024+off))).filterMap (·.1)).mapM
      ((S.prog.env t).locate (.sp .global) 1) = some (sources c p.ℓ x n col row h) := by
  rw [expand,split_from,sources,List.mapM_map]
  apply mapM_some
  intro i hi
  exact R.locate H ht (List.mem_filter.mp hi).1 (List.mem_filter.mp hi).2

theorem Region.destination :
    (((indices x).map (pair c x n col row h (1024+off))).filter (·.1.isSome)).mapM
      (fun p => (S.prog.env t).locate (.sp .shared) 1 p.2) =
      some (written t.2.1.val x n row off) := by
  rw [expand,split_some,written,List.mapM_map]
  apply mapM_some
  intro i hi
  exact R.place H ht (List.mem_filter.mp hi).1

theorem Region.fill :
    (((indices x).map (pair c x n col row h (1024+off))).filter (·.1.isNone)).mapM
      (fun p => (S.prog.env t).locate (.sp .shared) 1 p.2) =
      some (zeroed t.2.1.val x n row off) := by
  rw [expand,split_none,zeroed,List.mapM_map]
  apply mapM_some
  intro i hi
  exact R.place H ht (List.mem_filter.mp hi).1

end Lachesis.FA4SplitContext.Tile.Strip
