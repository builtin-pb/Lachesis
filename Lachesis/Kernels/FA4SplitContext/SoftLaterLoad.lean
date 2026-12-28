import Kernels.FA4SplitContext.SoftLoad
import Kernels.FA4SplitContext.PartialPair

/-! # Later blocks retain both the reduction and the pairs from the first load -/

namespace Lachesis.FA4SplitContext.Soft
set_option maxRecDepth 32768
set_option maxHeartbeats 2600000
open Front Flow Prepare Tile Partial Partial.Read
open FA4Causal (fr)
open FA4Causal.V (Bases)
open Corr.Fix (Block)
open Dispatch (Location)

variable {c : FA4SplitContext.Call} {p f a : Launched} {B : Block c} {S : Launches} {t : S.Thread}
  {D : Transcript} {i k j n m top prev : Nat} {tail : List (Entry Location)}

def lowerRegs := List.range' 2576 17
def lowerRaw := (List.range' 2544 32).reverse
def upperRaw := (List.range' 2593 32).reverse

theorem later_load (H : History c S p f a) (ht : t.1.val = 1) (hw : t.2.2.val < 256)
    (bound : top < 2^32)
    (next : ∀ g peak ref α,
      (∀ h < 64, bits (g (pairNext (h/2))) (32*(h%2)) 32 = D.raw (j+1) h) →
      Bases factor (twice (D.raw (j+1))) top peak α ref → peak < 2^32 → α < 2^32 →
      Walk (S.prog.env t) n 3015 (m+2) (fr pairKeys g ++
        (2651,ref)::(2652,α)::(2538,prev)::(2185,peak)::rest B t.2.2.val i k j) tail) :
    Walk (S.prog.env t) (n+48) 2967 m (advance B t.2.2.val i k j top prev)
      (retrieve t D (j+1) 2967 0 :: retrieve t D (j+1) 2985 1 :: tail) := by
  have text := Tile.text H ht
  refine tcLd (ds:=List.range' 2544 32) text (fun z => D.raw (j+1) (32*0+z)) rfl rfl rfl
    (addr_fits (by unfold stripe; have := inside hw; omega)) (tensorCells ht (room hw (by decide)))
    (fun _ _ => D.fits _ _) ?_
  refine segment (n:=n+30) text 17 (lowerRaw ++ advanceKeys) lowerRegs rfl
    (by decide +kernel) fun g low haveLow => ?_
  have firstX := reflect (f:=fun r => D.raw (j+1) (r-2544)) haveLow 0 lowerRaw []
    32 nextX rfl rfl (by decide +kernel)
  have x (z : Nat) (hz : z < 32) : g (nextX z) = D.raw (j+1) z := by
    rw [firstX _ hz]
    congr 1
    unfold nextX; omega
  have red := lower_red (x:=D.raw (j+1)) low x
  have paired := half_pair (x:=D.raw (j+1)) (j:=0) low (by decide) (by decide) (by decide)
    (fun _ h => by simpa using x _ h) (fun _ _ => D.fits _ _)
  refine tcLd (ds:=List.range' 2593 32) text (fun z => D.raw (j+1) (32*1+z)) rfl rfl rfl
    (addr_fits (by unfold stripe; have := inside hw; omega)) (tensorCells ht (room hw (by decide)))
    (fun _ _ => D.fits _ _) ?_
  refine segment text 29 (upperRaw ++ lowerRegs ++ lowerRaw ++ advanceKeys)
    (pairKeys ++ [2651,2652,2185]) rfl (by decide +kernel) fun v high known => ?_
  have highX := reflect (f:=fun r => D.raw (j+1) (32+(r-2593))) known 0 upperRaw []
    32 (fun z => nextX (32+z)) rfl rfl (by decide +kernel)
  have y (z : Nat) (hz : z < 32) : v (nextX (32+z)) = D.raw (j+1) (32+z) := by
    rw [highX _ hz]
    congr 1
    unfold nextX; omega
  have other := upper_red (x:=D.raw (j+1)) high y
  have upper := half_pair (x:=D.raw (j+1)) (j:=1) high (by decide) (by decide) (by decide)
    y (fun _ _ => D.fits _ _)
  have save := reflect (f:=g) known 32 lowerRegs upperRaw 16 pairNext rfl rfl (by decide +kernel)
  have score (z : Nat) (hz : z < 64) :
      bits (v (pairNext (z/2))) (32*(z%2)) 32 = D.raw (j+1) z := by
    by_cases lo : z < 32
    · rw [save _ (by omega)]
      exact paired z hz (by omega)
    exact upper z hz (by omega)
  rw [← known 2576 (g 2576) rfl] at red
  obtain ⟨center,fit,small⟩ := later_center high red other ((known 2542 top rfl).trans_lt bound)
  rw [known 1834 factor rfl,known 2542 top rfl] at center
  refine trim (f:=v) 0 (pairKeys ++ [2651,2652,2185]) pairKeys [] rfl rfl
    (by simp [List.all_eq_true]; exact fun x h => .inl h) ?_ (next v _ _ _ score center fit small)
  repeat' first | exact True.intro | refine And.intro rfl ?_

end Lachesis.FA4SplitContext.Soft
