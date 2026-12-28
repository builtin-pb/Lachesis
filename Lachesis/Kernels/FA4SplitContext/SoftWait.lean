import Kernels.FA4SplitContext.SoftStores

/-! # After publishing the two stores the lane waits for the correction group

The opening block has already waited for the previous ticket at PC 2403.
Its second wait uses the other parity. Each later block toggles the
register in the back edge and uses its current value for the wait. -/

namespace Lachesis.FA4SplitContext.Soft
set_option maxRecDepth 32768
set_option maxHeartbeats 2000000
open Front Flow Prepare Tile Partial.Read
open FA4Causal (fr flip_)
open Dispatch (Location)
open Corr.Fix (Block Below)

variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {n m i k j top prev α : Nat} {tail : List (Entry Location)}
  {D : Transcript} {B : Block c} {g : Nat → Nat}

def readFlag (t : S.Thread) (pc off v : Nat) :=
  observe pc (event t off) (Phase.odd .parity (v%2))

theorem first_stores (H : History c S p f a) (ht : t.1.val = 1) (hw : t.2.2.val < 256)
    (next : (∀ h < 32, emitted 2749 g h = D.cell 0 h) →
      Walk (S.prog.env t) n 2894 (m+7) (fr (probs 2749) g ++
        (2185,top)::first B t.2.2.val i k) tail) :
    Walk (S.prog.env t) (n+33) 2861 m (fr (packed 2749) g ++
        (2185,top)::first B t.2.2.val i k)
      (stores f t D 0 2861 ++ readFlag t 2893 208 (i+k) :: tail) := by
  have code := Tile.text H ht
  let b := (2185,top)::first B t.2.2.val i k
  have low : Below 2432 b := Corr.Fix.below (ks:=b) (b:=[]) (by simp [Below]) rfl
  have small : Below 2432 (fr (packed 2749) g ++ b) := Corr.Fix.below low rfl
  refine stores_walk H ht hw (.inl ⟨rfl,rfl⟩) rfl rfl rfl rfl small fun saved => ?_
  refine Go.alu (w:=(i+k)%2) code rfl rfl rfl rfl rfl
    (by rw [flip_ (i+k+1)]; omega) ?_
  refine Tile.wait code rfl rfl (disp hw (by decide) rfl) (barloc H ht hw 208 rfl (by decide))
    rfl ?_
  refine trim (f:=g) 2 (packed 2749) (probs 2749) [2472,2471] rfl rfl
    (by decide +kernel) ?_ (next saved)
  repeat' first | exact True.intro | refine And.intro rfl ?_

theorem later_stores (H : History c S p f a) (ht : t.1.val = 1) (hw : t.2.2.val < 256)
    (next : (∀ h < 32, emitted 3086 g h = D.cell (j+1) h) →
      Walk (S.prog.env t) n 3230 (m+7) (fr (probs 3086) g ++
        (2652,α)::(2538,prev)::(2185,top)::rest B t.2.2.val i k j) tail) :
    Walk (S.prog.env t) (n+32) 3198 m (fr (packed 3086) g ++
        (2652,α)::(2538,prev)::(2185,top)::rest B t.2.2.val i k j)
      (stores f t D (j+1) 3198 ++ readFlag t 3229 208 (i+(k+j+1)) :: tail) := by
  have code := Tile.text H ht
  let b := (2652,α)::(2538,prev)::(2185,top)::rest B t.2.2.val i k j
  have low : Below 2865 b := Corr.Fix.below (ks:=b) (b:=[]) (by simp [Below]) rfl
  have small : Below 2865 (fr (packed 3086) g ++ b) := Corr.Fix.below low rfl
  refine stores_walk H ht hw (.inr ⟨rfl,rfl⟩) rfl rfl rfl rfl small fun saved => ?_
  refine Tile.wait code rfl rfl (disp hw (by decide) rfl) (barloc H ht hw 208 rfl (by decide))
    rfl ?_
  refine trim (f:=g) 1 (packed 3086) (probs 3086) [2904] rfl rfl
    (by decide +kernel) ?_ (next saved)
  repeat' first | exact True.intro | refine And.intro rfl ?_

end Lachesis.FA4SplitContext.Soft
