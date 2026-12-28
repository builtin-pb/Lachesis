import Kernels.FA4SplitContext.SoftEmit
import Kernels.FA4SplitContext.SoftGive
import Kernels.FA4SplitContext.CorrTensorWait

/-! # Storage order of the two score halves and their releases -/

namespace Lachesis.FA4SplitContext.Soft
set_option maxRecDepth 32768
set_option maxHeartbeats 2500000
open Front Flow Prepare Tile Partial.Read
open FA4Causal (fr Weighs)
open FA4Causal.V (halfOf)
open Corr.Fix (Below)
open Dispatch (Location)

variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {n m pc j q : Nat} {tail : List (Entry Location)}
  {D : Transcript} {r : Regs} {g : Nat → Nat}

def stores (f : Launched) (t : S.Thread) (D : Transcript) (j pc : Nat) :=
  let e := S.prog.env t
  tensorWait e pc false ::
  place t D j (pc+9) 0 ::
  tensorWait e (pc+10) true ::
  fenceAt (pc+11) .tcBefore ::
  release (pc+13) (event t 112) ::
  place t D j (pc+22) 1 ::
  tensorWait e (pc+23) true ::
  fenceAt (pc+24) .tcBefore ::
  warpSync e (pc+25) ::
  give f t (pc+26)

theorem formed.saved {s shift : Nat} {x : Nat → Nat}
    (done : formed s shift x q g)
    (saved : ∀ i < 32, emitted q g i = D.cell j i) :
    ∀ i < 64, Weighs s shift (x i) (g (P q i)) (halfOf (D.cell j) i) := by
  intro i hi
  unfold halfOf
  rw [← saved _ (by omega)]
  exact done i hi

private theorem full {h : Nat → Nat} {y : Nat → Nat}
    (lo : ∀ i < 16, h (16*0+i) = y (16*0+i))
    (hi : ∀ i < 16, h (16*1+i) = y (16*1+i)) :
    ∀ i < 32, h i = y i := by
  intro i h
  by_cases ok : i < 16
  · simpa using lo i ok
  rw [show i = 16*1+(i-16) by omega]
  exact hi (i-16) (by omega)

theorem stores_walk (H : History c S p f a) (ht : t.1.val = 1) (hw : t.2.2.val < 256)
    (site : (pc=2861 ∧ q=2749) ∨ (pc=3198 ∧ q=3086))
    (lo : r.lookup 1671 = some (addr t.2.2.val 32))
    (hi : r.lookup 1848 = some (addr t.2.2.val 48))
    (firstBar : r.lookup 1847 = some (loc t.2.2.val 112))
    (secondBar : r.lookup 1849 = some (loc t.2.2.val 128))
    (small : Below (if pc=2861 then 2432 else 2865) (fr (packed q) g ++ r))
    (next : (∀ i < 32, emitted q g i = D.cell j i) →
      Walk (S.prog.env t) n (pc+31) (m+7) (fr (packed q) g ++ r) tail) :
    Walk (S.prog.env t) (n+31) pc m (fr (packed q) g ++ r)
      (stores f t D j pc ++ tail) := by
  have code := Tile.text H ht
  have lower := barloc H ht hw 112 (by decide) (by decide)
  simp only [stores,List.cons_append]
  have which : (pc+1=2862 ∧ q=2749) ∨ (pc+1=3199 ∧ q=3086) := by omega
  have endsite : pc+26=2887 ∨ pc+26=3224 := by omega
  rcases site with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  all_goals
    refine tcWait code rfl rfl ?_
    refine emit (u:=0) H ht hw which (.inl rfl) lo small fun x => ?_
    refine tcWait code rfl rfl ?_
    refine plain_fence code rfl rfl ?_
    refine Go.alu (w:=1) code rfl rfl rfl rfl rfl rfl ?_
    refine arrive (tx:=0) code rfl rfl (disp hw (by decide) ?_) lower rfl rfl (by decide)
      fun y => Corr.Fix.trim 2 small rfl rfl ?_
    · exact firstBar
    refine emit (u:=1) H ht hw which (.inr rfl) hi small fun z => ?_
    refine tcWait code rfl rfl ?_
    refine plain_fence code rfl rfl ?_
    refine warp_bar code rfl rfl ?_
    refine give_walk H ht hw endsite ?_ small (next (full x z))
    exact secondBar

end Lachesis.FA4SplitContext.Soft
