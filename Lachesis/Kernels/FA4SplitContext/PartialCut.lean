import Kernels.FA4SplitContext.PartialSchedule

/-! # The two masks end at the request's last key, even on a short final tile -/

namespace Lachesis.FA4SplitContext.Partial.Read
set_option maxRecDepth 16384
open Front Flow
open FA4Causal (wd Fits32 wd_nat wd_max wd_shl wd_sub negInf)
open FA4Causal.V (ones_)
variable {n a : Nat} {f : Nat → Nat}

theorem cutoff (h : Facts f 2411 236) (ha : a < 1024) (hn : n ≤ 65536)
    (count : f 1861 = n) (tile : f 1884 = a) :
    ∀ j < 2, f (firstWord j) < 2^32 ∧ ∀ b < 32,
      (f (firstWord j)).testBit b = decide (32*j+b < n-64*a) := by
  have e1 : (AluOp.max 32 true).gives [f 1884,0] (f 1952) := h 2411 rfl
  have e2 : (AluOp.shl 32).gives [f 1952,6] (f 1953) := h 2412 rfl
  have e3 : (AluOp.sub 32).gives [f 1861,f 1953] (f 1954) := h 2413 rfl
  have e4 : (AluOp.sub 32).gives [32,f 1954] (f 1955) := h 2414 rfl
  have e5 : (AluOp.max 32 true).gives [f 1955,0] (f 1956) := h 2415 rfl
  have e6 : AluOp.mov.gives [4294967295] (f 1957) := h 2416 rfl
  have e7 : (AluOp.shr 32 false).gives [f 1957,f 1956] (f 1958) := h 2417 rfl
  have e8 : (AluOp.sub 32).gives [64,f 1954] (f 2054) := h 2513 rfl
  have e9 : (AluOp.max 32 true).gives [f 2054,0] (f 2055) := h 2514 rfl
  have e10 : (AluOp.shr 32 false).gives [f 1957,f 2055] (f 2056) := h 2515 rfl
  have t : f 1952 = wd a := by
    rw [(gives_apply rfl).mp e1,tile,←wd_nat (show a < 2^32 by omega),
      show (0:Nat)=wd 0 from rfl,wd_max (by unfold Fits32; omega) (by decide),max_eq_left (by omega),
      wd_nat (show a < 2^32 by omega)]
    exact (wd_nat (show a < 2^32 by omega)).symm
  have shifted : f 1953 = wd (a*2^6) := by
    rw [(gives_apply rfl).mp e2,t,wd_shl _ (by decide)]
  let z : Int := n-a*2^6
  have fit : Fits32 z := by unfold Fits32 z; omega
  have key : f 1954 = wd z := by
    rw [(gives_apply rfl).mp e3,count,←wd_nat (show n < 2^32 by omega),shifted,wd_sub]
  intro j hj
  have one : f (firstWord j) < 2^32 ∧ ∀ b < 32,
      (f (firstWord j)).testBit b = decide (((32*j+b : Nat):Int)<z) := by
    have most : 32*j ≤ 96 := by omega
    have diff : Fits32 (32+(↑(32*j : Nat):Int)-z) := by unfold Fits32 z; omega
    rcases (by omega : j=0 ∨ j=1) with rfl|rfl
    · exact ones_ (c:=f 1955) fit most
        (by rw [(gives_apply rfl).mp e4,key]; exact wd_sub 32 z)
        ((gives_apply rfl).mp e5) ((gives_apply rfl).mp e6) ((gives_apply rfl).mp e7) diff
    exact ones_ (c:=f 2054) fit most
      (by rw [(gives_apply rfl).mp e8,key]; exact wd_sub 64 z)
      ((gives_apply rfl).mp e9) ((gives_apply rfl).mp e6) ((gives_apply rfl).mp e10) diff
  refine ⟨one.1,fun b hb => ?_⟩
  rw [one.2 b hb]
  simp only [decide_eq_decide]
  unfold z
  omega

theorem kept (h : Facts f 2411 236) (ha : a < 1024) (hn : n ≤ 65536)
    (count : f 1861 = n) (tile : f 1884 = a) :
    ∀ i < 64, f (masked 2418 i) = if 64*a+i < n then f (firstX i) else negInf := by
  intro i hi
  have rest : Facts f 2418 193 := h.part 2418 2611 (by decide) (by decide)
  rw [masks_applied rest masked_sites (cutoff h ha hn count tile) i hi]
  split <;> split <;> first | rfl | omega

end Lachesis.FA4SplitContext.Partial.Read
