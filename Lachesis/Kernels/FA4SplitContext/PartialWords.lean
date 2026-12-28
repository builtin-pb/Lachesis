import Kernels.FA4SplitContext.CorrFinal
import Kernels.FA4Causal.Lanes
import Kernels.FA4Causal.CloseWords

/-! # One correction warp's arithmetic for a partial component

The shared vector write combines four independent results. Project
the actual packed products onto the component read by the epilogue.
The log expression uses the matching row's retained sum and reference.
-/

namespace Lachesis.FA4SplitContext.Corr.Fix
open Flow
open FA4Causal (G negInf)
open FA4Causal.V (two pack_parts)
open Lachesis.Float (f32)
variable {x y k d j i l s z : Nat} {v : Nat → Nat} {F : Final}

def Final.vector (F : Final) (n x : Nat) :=
  ∃ r, F.recip r ∧ G .mul [n,r] x

def Final.log (F : Final) (s l : Nat) :=
  ∃ g a h, Float.Holds .lg2 true [F.total] g ∧ G .fma [s,F.ref,g] a ∧
    G .mul [a,0x3f317218] h ∧ l = AluOp.selp.apply [h,negInf,F.nz]

private theorem at_pair (hx : x < 2^32) (hy : y < 2^32) :
    bits (pair x y) 0 32 = x ∧ bits (pair x y) 32 32 = y := by
  have hp := pack_parts (show (AluOp.pack 32).gives [x,y] (pair x y) from
    (gives_apply rfl).mpr rfl)
  rwa [Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt hy] at hp

theorem lanes (bound : ∀ i < 8, v i < 2^32) (fit : y < 2^32)
    (prod : product v y k z) (hk : k < 4) :
    G .mul [v (2*k),y] (bits z 0 32) ∧ G .mul [v (2*k+1),y] (bits z 32 32) := by
  have pack := at_pair (bound (2*k) (by omega)) (bound (2*k+1) (by omega))
  have dup := at_pair fit fit
  have a := two prod (by decide : 0 < 2)
  have b := two prod (by decide : 1 < 2)
  simp only [List.map_cons,List.map_nil,Nat.mul_zero,Nat.mul_one,pack.1,pack.2,dup.1,dup.2] at a b
  exact ⟨a,b⟩

theorem Final.chunk.component {ys : List Nat} (h : F.chunk j d ys)
    (hj : j < 16) (hd : d < 2) (hi : i < 4) (sel : ys[i]? = some x) :
    F.vector (F.accum j (4*d+i)) x := by
  obtain ⟨r,u,w,recip,lo,high,rfl⟩ := h
  obtain ⟨a,b⟩ := lanes (F.small j hj) recip.1 lo (by omega)
  obtain ⟨c,e⟩ := lanes (F.small j hj) recip.1 high (by omega)
  refine ⟨r,recip,?_⟩
  rcases show i=0 ∨ i=1 ∨ i=2 ∨ i=3 by omega with rfl|rfl|rfl|rfl
  · obtain rfl := Option.some.inj (show some (bits u 0 32) = some x from sel)
    rw [show 4*d+0 = 2*(2*d) by omega]
    exact a
  · obtain rfl := Option.some.inj (show some (bits u 32 32) = some x from sel)
    rw [show 4*d+1 = 2*(2*d)+1 by omega]
    exact b
  · obtain rfl := Option.some.inj (show some (bits w 0 32) = some x from sel)
    rw [show 4*d+2 = 2*(2*d+1) by omega]
    exact c
  obtain rfl := Option.some.inj (show some (bits w 32 32) = some x from sel)
  rw [show 4*d+3 = 2*(2*d+1)+1 by omega]
  exact e

theorem Final.active (fin : (f32.ex false F.total).fin)
    (pos : 0 < FA4Causal.value f32 F.total) : F.nz = 1 := by
  have test := (FA4Causal.nonzero_iff fin).2 pos.ne'
  change (if FA4Causal.nonzero F.total then 1 else 0) = 1
  rw [if_pos test]

end Lachesis.FA4SplitContext.Corr.Fix
