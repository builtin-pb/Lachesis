import Kernels.FA4SplitContext.SoftForm
import Kernels.FA4SplitContext.PartialBase
import Kernels.FA4SplitContext.PartialCut
import Kernels.FA4SplitContext.CorrTensorCells

/-! # First pair of tensor loads, mask and opening reference -/

namespace Lachesis.FA4SplitContext.Soft
set_option maxRecDepth 32768
set_option maxHeartbeats 1000000
open Front Flow Prepare Tile Partial Partial.Read
open FA4Causal (fr Greatest words Centre negInf)
open Corr.Fix (Block)
open Dispatch (Location)

variable {c : FA4SplitContext.Call} {p f a : Launched} {B : Block c} {S : Launches} {t : S.Thread}
  {D : Transcript} {tid i k j n m : Nat} {tail : List (Entry Location)}

def retrieve (t : S.Thread) (D : Transcript) (j pc u : Nat) :=
  let x := t.2.1.val
  let tid := t.2.2.val
  tcRead (S.prog.env t) pc (addr tid (32*u)) (rowCells x tid (stripe tid (32*u)) 32)
    (fun i => D.raw j (32*u+i))

theorem score_small (D : Transcript) (hi n j i : Nat) : D.score hi n j i < 2^32 := by
  unfold Transcript.score
  split
  · decide
  exact D.fits _ _

def firstLoaded (B : Block c) (D : Transcript) (tid i k : Nat) :=
  restore (List.range' 1919 32) (fun j => D.raw 0 (32*1+j))
    (restore (List.range' 1886 32) (fun j => D.raw 0 (32*0+j)) (first B tid i k))

def firstLoadKeys :=
  (List.range' 1919 32).reverse ++ ((List.range' 1886 32).reverse ++ firstKeys)

private theorem extract {g : Nat → Nat}
    (known : ∀ r v, (firstLoaded B D tid i k).lookup r = some v → g r = v) :
    ∀ h < 64, g (firstX h) = D.raw 0 h := by
  have low := reflect (f:=fun r => D.raw 0 (r-1886)) known 32 (List.range' 1886 32).reverse
    (List.range' 1919 32).reverse 32 firstX rfl rfl (by decide +kernel)
  have high := reflect (f:=fun r => D.raw 0 (32+(r-1919))) known 0 (List.range' 1919 32).reverse
    [] 32 (fun h => firstX (32+h)) rfl rfl (by decide +kernel)
  intro h hh
  by_cases lt : h < 32
  · rw [low h lt]
    congr 1
    unfold firstX; omega
  rw [show h = 32+(h-32) by omega,high (h-32) (by omega)]
  congr 1
  unfold firstX; omega

theorem opening (H : History c S p f a) (ht : t.1.val = 1)
    (next : ∀ g top ref,
      (∀ h < 64, g (masked 2418 h) = D.score (high c B.b B.s) (c.nk B.b) 0 h) →
      Greatest (words (twice (D.score (high c B.b B.s) (c.nk B.b) 0))) top →
      Centre top ref → top < 2^32 →
      Walk (S.prog.env t) n 2647 m (fr maskedKeys g ++
        (2187,ref)::(2185,top)::first B tid i k) tail) :
    Walk (S.prog.env t) (n+237) 2410 m (firstLoaded B D tid i k) tail := by
  refine segment (Tile.text H ht) 237 firstLoadKeys (maskedKeys ++ [2187,2185]) rfl
    (by decide +kernel) fun g facts known => ?_
  have got : Facts g 2411 236 := facts.part 2411 2647 (by decide) (by decide)
  have x := extract known
  have block : high c B.b B.s ≤ 1024 := (H.contract.block_bounds B.hb B.hs).2.2.2.2.2.2.1
  have masked_eq (h : Nat) (hh : h < 64) :
      g (masked 2418 h) = D.score (high c B.b B.s) (c.nk B.b) 0 h := by
    have at_ := kept (a:=high c B.b B.s-1) got (by omega) (H.contract.nk_bounds B.hb).2
      (known _ _ rfl) (known _ _ rfl) h hh
    rw [at_,x h hh,Transcript.score]
    unfold Partial.start
    split <;> split <;> first | rfl | omega
  obtain ⟨peak,center,room⟩ := first_center got
  rw [show twice (fun i => g (masked 2418 i)) =
      twice (D.score (high c B.b B.s) (c.nk B.b) 0) from
      funext fun i => masked_eq _ (Nat.mod_lt i (by decide))] at peak
  have low : Corr.Fix.Below 1886 (first B tid i k) :=
    Corr.Fix.below (ks:=first B tid i k) (b:=[]) (by simp [Corr.Fix.Below]) rfl
  let keys := maskedKeys ++ [2187,2185]
  refine Corr.Fix.trimMany (saved:=fr keys g) 130 low rfl rfl ?_
    (next g _ _ masked_eq peak center room)
  exact FA4Causal.V.Keeps.part 0 keys keys [] rfl rfl
    (by simp [List.all_eq_true])

theorem first_load (H : History c S p f a) (ht : t.1.val = 1) (hw : t.2.2.val < 256)
    (next : Walk (S.prog.env t) n 2410 (m+2)
      (firstLoaded B D t.2.2.val i k) tail) :
    Walk (S.prog.env t) (n+3) 2407 m (first B t.2.2.val i k)
      (retrieve t D 0 2407 0 :: retrieve t D 0 2409 1 :: tail) := by
  have text := Tile.text H ht
  refine tcLd (ds:=List.range' 1886 32) text (fun j => D.raw 0 (32*0+j)) rfl rfl rfl
    (addr_fits (by unfold stripe; have := inside hw; omega)) (tensorCells ht (room hw (by decide)))
    (fun _ _ => D.fits _ _) ?_
  refine segment (n:=n+1) text 1 ((List.range' 1886 32).reverse ++ firstKeys) [] rfl
    (by decide +kernel) fun _ _ _ => ?_
  exact tcLd (ds:=List.range' 1919 32) text (fun j => D.raw 0 (32*1+j)) rfl rfl rfl
    (addr_fits (by unfold stripe; have := inside hw; omega)) (tensorCells ht (room hw (by decide)))
    (fun _ _ => D.fits _ _) next

end Lachesis.FA4SplitContext.Soft
