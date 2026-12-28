import Kernels.FA4SplitContext.PartialSchedule
import Kernels.FA4SplitContext.PartialRed

/-! # Reference and rescaling factor at each counted arrival -/

namespace Lachesis.FA4SplitContext.Partial.Read
set_option maxRecDepth 16384
open Front Flow
open FA4Causal (G Centre Greatest words negInf oneW)
open FA4Causal.V (G_lt centre_ sel_ bases_ Bases)
open Lachesis.Float (f32)

variable {f x : Nat → Nat} {m : Nat}

theorem first_center (h : Facts f 2411 236) :
    Greatest (words (twice fun i => f (masked 2418 i))) (f 2185) ∧
    Centre (f 2185) (f 2187) ∧ f 2185 < 2^32 := by
  have pick : G (.pick true false 3) [f 2184,f 2182,f 2183] (f 2185) := h 2644 rfl
  have test : (AluOp.fsetp ⟨true,false,true,true⟩ f32 false 1).gives
      [f 2185,negInf] (f 2186) := h 2645 rfl
  have choose : AluOp.selp.gives [f 2185,0,f 2186] (f 2187) := h 2646 rfl
  exact ⟨maximum (h.part 2611 2645 (by decide) (by decide)) greatest_sites,centre_ test choose rfl,
    G_lt pick⟩

theorem later_center (h : Facts f 2986 29) (lower : Red x 0 (f 2576))
    (upper : Red x 1 (f 2625)) (prev : f 2542 < 2^32) :
    Bases (f 1834) (twice x) (f 2542) (f 2185) (f 2652) (f 2651) ∧
    f 2185 < 2^32 ∧ f 2652 < 2^32 := by
  have m0 : G (.pick true false 2) [f 2576,negInf] (f 2642) := h 3003 rfl
  have m1 : G (.pick true false 2) [f 2642,f 2625] (f 2643) := h 3004 rfl
  have m2 : G (.pick true false 2) [f 2643,f 2542] (f 2644) := h 3005 rfl
  have a : (AluOp.fsetp ⟨true,false,true,false⟩ f32 false 1).gives
      [f 2644,negInf] (f 2645) := h 3006 rfl
  have b : AluOp.selp.gives [f 2644,0,f 2645] (f 2646) := h 3007 rfl
  have d : G .sub [f 2542,f 2646] (f 2647) := h 3008 rfl
  have e : G .mul [f 1834,f 2647] (f 2648) := h 3009 rfl
  have g : Float.Holds .ex2 false [f 2648] (f 2649) := h 3010 rfl
  have k : (AluOp.fsetp ⟨false,true,true,false⟩ f32 false 1).gives
      [f 2648,3238002688] (f 2650) := h 3011 rfl
  have top : AluOp.selp.gives [f 2542,f 2644,f 2650] (f 2185) := h 3012 rfl
  have base : AluOp.selp.gives [f 2542,f 2646,f 2650] (f 2651) := h 3013 rfl
  have scale : AluOp.selp.gives [oneW,f 2649,f 2650] (f 2652) := h 3014 rfl
  refine ⟨bases_ (red_max lower upper m0 m1 m2) a b rfl d e g k top base scale,?_,?_⟩
  · rw [sel_ top]; split <;> first | exact G_lt m2 | exact prev
  rw [sel_ scale]; split <;> first | exact g.1 | decide

end Lachesis.FA4SplitContext.Partial.Read
