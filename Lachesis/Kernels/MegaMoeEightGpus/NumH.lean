import Kernels.MegaMoeEightGpus.NumG

/-! # The first epilogue's arithmetic: a number between the products

`Made` is the text from the conversion of two gates to the product with their weights, line by line (3526 to 3558, and 23 times more). -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace Lachesis.MegaMoeEightGpus.Num
open Lachesis.Float FloatLib.Floats.Formats.BinaryInterchange

/-! ## Moving bits -/

theorem bits_two32 {i a b : ℕ} (hi : i < 2) (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) : bits (cat 32 b a) (32 * i) 32 = sel i a b := bits_cat hi ha hb
theorem bits_xor (a b k w : ℕ) : bits (a ^^^ b) k w = bits a k w ^^^ bits b k w := by unfold bits; rw [Nat.xor_div_two_pow, Nat.xor_mod_two_pow]
theorem bits_and (a b k w : ℕ) : bits (a &&& b) k w = bits a k w &&& bits b k w := by unfold bits; rw [Nat.and_div_two_pow, Nat.and_mod_two_pow]
theorem half_mod (x : ℕ) {i : ℕ} (hi : i < 2) : bits (x % 2 ^ 32) (16 * i) 16 = bits x (16 * i) 16 := by unfold bits; rcases two hi with rfl | rfl <;> omega
theorem half_lt (x i : ℕ) : bits x i 16 < 2 ^ 16 := Nat.mod_lt _ (by decide)

/-- Each half of a register, shifted to the upper sixteen bits. -/
theorem lift_low {G g : ℕ} (h : (AluOp.shl 32).gives [G, 16] g) : g = 2 ^ 16 * bits G 0 16 := by
  rw [show g = (G <<< 16) % 2 ^ 32 from beq_iff_eq.1 h, Nat.shiftLeft_eq]; unfold bits; omega
theorem lift_high {G g : ℕ} (h : (AluOp.and 32).gives [G, 4294901760] g) : g = 2 ^ 16 * bits G 16 16 := by
  rw [show g = (G &&& 4294901760) % 2 ^ 32 from beq_iff_eq.1 h]
  have h1 : (G &&& 4294901760) / 2 ^ 16 = G / 2 ^ 16 % 2 ^ 16 := by rw [Nat.and_div_two_pow, show 4294901760 / 2 ^ 16 = 2 ^ 16 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
  have h2 : (G &&& 4294901760) % 2 ^ 16 = 0 := by rw [Nat.and_mod_two_pow, show 4294901760 % 2 ^ 16 = 0 by decide, Nat.and_zero]
  unfold bits; omega
theorem lift_lt (x i : ℕ) : 2 ^ 16 * bits x i 16 < 2 ^ 32 := by have := half_lt x i; omega

/-- **The value's sign, put back on its held magnitude.** -/
theorem signed {U M X Y V : ℕ} (h1 : (AluOp.xor 32).gives [U, 0x41204120] X) (h2 : (AluOp.and 32).gives [X, 2147516416] Y) (h3 : (AluOp.xor 32).gives [M, Y] V) {i : ℕ} (hi : i < 2) :
    bits V (16 * i) 16 = bits M (16 * i) 16 ^^^ (bits U (16 * i) 16 &&& 2 ^ 15) := by
  rw [show V = (M ^^^ Y) % 2 ^ 32 from beq_iff_eq.1 h3, show Y = (X &&& 2147516416) % 2 ^ 32 from beq_iff_eq.1 h2, show X = (U ^^^ 0x41204120) % 2 ^ 32 from beq_iff_eq.1 h1,
    half_mod _ hi, bits_xor, half_mod _ hi, bits_and, half_mod _ hi, bits_xor,
    show bits 0x41204120 (16 * i) 16 = 0x4120 by rcases two hi with rfl | rfl <;> decide, show bits 2147516416 (16 * i) 16 = 2 ^ 15 by rcases two hi with rfl | rfl <;> decide,
    Nat.and_xor_distrib_right, show 0x4120 &&& 2 ^ 15 = 0 by decide, Nat.xor_zero]

/-! ## A change of sign -/

theorem flt_ex {o : Arith} {xs ys : List ℕ} {v : ℕ} (h : xs.map (f32.ex false) = ys.map (f32.ex false)) (g : (AluOp.flt o f32 1 .rn false false).gives xs v) : (AluOp.flt o f32 1 .rn false false).gives ys v := by
  have : (AluOp.flt o f32 1 .rn false false).lanes xs = (AluOp.flt o f32 1 .rn false false).lanes ys := by
    have e1 := AluOp.lanes_flt_one o f32 .rn false false xs
    have e2 := AluOp.lanes_flt_one o f32 .rn false false ys
    rw [e1, e2, h]
  unfold AluOp.gives AluOp.unspec AluOp.apply at g ⊢
  simpa only [this] using g

/-- What the kernel's sign change makes of a number has the value of the number with its sign turned. -/
theorem neg_ex {x y : ℕ} (hx : x < 2 ^ 32) (h : (AluOp.flt .neg f32 1 .rn false false).gives [x] y) : f32.ex false y = f32.ex false (x ^^^ 2 ^ 31) := by
  have c2 : x % 2 ^ 31 < 2 ^ 31 := Nat.mod_lt _ (by decide)
  have low : (x ^^^ 2 ^ 31) % 2 ^ 31 = x % 2 ^ 31 := by rw [Nat.xor_mod_two_pow, Nat.mod_self, Nat.xor_zero]
  have high : (x ^^^ 2 ^ 31) / 2 ^ 31 = x / 2 ^ 31 ^^^ 1 := by rw [Nat.xor_div_two_pow, Nat.div_self (by decide)]
  have lt : x ^^^ 2 ^ 31 < 2 ^ 32 := Nat.xor_lt_two_pow hx (by decide)
  obtain ⟨s, e1, e2, e3⟩ : ∃ s : Bool, f32.ex false x = coded s (x % 2 ^ 31) ∧ f32.ex false (x ^^^ 2 ^ 31) = coded (!s) (x % 2 ^ 31) ∧ x ^^^ 2 ^ 31 = f32.sign (!s) + x % 2 ^ 31 := by
    rcases (by omega : x / 2 ^ 31 = 0 ∨ x / 2 ^ 31 = 1) with h | h <;> rw [h] at high
    · have h3 : x ^^^ 2 ^ 31 = 2 ^ 31 + x % 2 ^ 31 := by rw [show 0 ^^^ 1 = 1 by decide] at high; omega
      exact ⟨false, ex_coded c2 (by simp only [Bool.false_eq_true, ite_false]; omega), ex_coded c2 (by simp only [Bool.not_false, ite_true]; omega), h3⟩
    · have h3 : x ^^^ 2 ^ 31 = 0 + x % 2 ^ 31 := by rw [show 1 ^^^ 1 = 0 by decide] at high; omega
      exact ⟨true, ex_coded c2 (by simp only [ite_true]; omega), ex_coded c2 (by simp only [Bool.not_true, Bool.false_eq_true, ite_false]; omega), h3⟩
  have ev : (Arith.neg).eval .rn ([x].map (f32.ex false)) = coded (!s) (x % 2 ^ 31) := by
    simp only [List.map_cons, List.map_nil, Arith.eval, e1]
    unfold coded; split_ifs <;> rfl
  by_cases ht : x % 2 ^ 31 ≤ top
  · have rd : f32.round .rn false false (coded (!s) (x % 2 ^ 31)) = some (x ^^^ 2 ^ 31) := by
      rcases Nat.lt_or_eq_of_le ht with h1 | h1
      · rw [← e2]; exact f32_round_ex _ lt (by rw [e2, coded, ite_eq_left h1]; rfl)
      · rw [e3, h1]; cases s <;> decide +kernel
    rw [(AluOp.gives_flt_some (by rw [ite_eq_right (by simp), ev]; exact rd)).1 h]
  · have h2 := (AluOp.gives_flt_none (by rw [ite_eq_right (by simp), ev, coded, ite_eq_right (by omega), ite_eq_right (by omega)]; rfl)).1 h
    have h2 : y < 2 ^ 32 ∧ (f32.model y).isNaN = true := h2
    rw [e2, coded, ite_eq_right (by omega), ite_eq_right (by omega)]
    unfold Fmt.ex Fmt.decode; simp [h2.2]

/-! ## The text's lines -/

/-- **What the text makes of two gates `x0 x1`, two values `v0 v1` and two weights**, line by line: `T` has the two numbers. -/
inductive Made (x0 x1 v0 v1 w0 w1 T : ℕ) : Prop
  | mk {G U H Ua Ta M X Y V g0 g1 n0 n1 N S p0 p1 P A r0 r1 Gs Rs B u0 u1 Us C Ws : ℕ}
    (gates : toBf.gives [x1, x0] G) (values : toBf.gives [v1, v0] U)
    (hold : (flb (.pick false false 2) 2).gives [G, 0x41204120] H)
    (mag : (flb .abs 2).gives [U] Ua) (magTen : (flb .abs 2).gives [0x41204120] Ta) (holdMag : (flb (.pick false false 2) 2).gives [Ua, Ta] M)
    (signs : (AluOp.xor 32).gives [U, 0x41204120] X) (sign : (AluOp.and 32).gives [X, 2147516416] Y) (back : (AluOp.xor 32).gives [M, Y] V)
    (low : (AluOp.shl 32).gives [H, 16] g0) (high : (AluOp.and 32).gives [H, 4294901760] g1)
    (neg0 : (fl .neg 1).gives [g0] n0) (neg1 : (fl .neg 1).gives [g1] n1) (packN : (AluOp.pack 32).gives [n0, n1] N)
    (byLog : (fl .mul 2).gives [N, 4591606991553079867] S)
    (ex0 : Holds .ex2 true [bits S 0 32] p0) (ex1 : Holds .ex2 true [bits S 32 32] p1) (packP : (AluOp.pack 32).gives [p0, p1] P)
    (plus : (fl .add 2).gives [4575657222473777152, P] A)
    (rcp0 : Holds .rcp true [bits A 0 32] r0) (rcp1 : Holds .rcp true [bits A 32 32] r1) (packG : (AluOp.pack 32).gives [g0, g1] Gs) (packR : (AluOp.pack 32).gives [r0, r1] Rs)
    (silu : (fl .mul 2).gives [Gs, Rs] B)
    (lowV : (AluOp.shl 32).gives [V, 16] u0) (highV : (AluOp.and 32).gives [V, 4294901760] u1) (packU : (AluOp.pack 32).gives [u0, u1] Us)
    (byValue : (fl .mul 2).gives [B, Us] C) (packW : (AluOp.pack 32).gives [w0, w1] Ws) (byWeight : (fl .mul 2).gives [C, Ws] T) : Made x0 x1 v0 v1 w0 w1 T

theorem pack_is {a b T : ℕ} (h : (AluOp.pack 32).gives [a, b] T) : T = cat 32 b a := beq_iff_eq.1 h

/-- **Each of the two is the layer's number** for its gate, value and weight. -/
theorem Made.activated {x0 x1 v0 v1 w0 w1 T : ℕ} (h : Made x0 x1 v0 v1 w0 w1 T) (h0 : w0 < 2 ^ 32) (h1 : w1 < 2 ^ 32) {i : ℕ} (hi : i < 2) : Activated (sel i x0 x1) (sel i v0 v1) (sel i w0 w1) (bits T (32 * i) 32) := by
  obtain ⟨hG, hU, hH, hUa, hTa, hM, hX, hY, hV, l1, l2, hn0, hn1, hN, hS, hp0, hp1, hP, hA, hr0, hr1, hGs, hRs, hB, l3, l4, hUs, hC, hWs, hT⟩ := h
  have g := convert_two (by decide) hG hi
  have u := convert_two (by decide) hU hi
  have gh := half_two hH hi
  have ua := half_two hUa hi
  have ta := half_two hTa hi
  have um := half_two hM hi
  have sg := signed hX hY hV hi
  simp only [List.map_cons, List.map_nil, show bits 0x41204120 (16 * i) 16 = ten by rcases two hi with rfl | rfl <;> decide] at gh ua ta um
  have eta : bits _ (16 * i) 16 = ten := (AluOp.gives_flt_some (r := ten) (by decide +kernel)).1 ta
  rw [eta] at um
  obtain rfl := pack_is hN
  obtain rfl := pack_is hP
  obtain rfl := pack_is hGs
  obtain rfl := pack_is hRs
  obtain rfl := pack_is hUs
  obtain rfl := pack_is hWs
  obtain rfl := lift_low l1
  obtain rfl := lift_high l2
  obtain rfl := lift_low l3
  obtain rfl := lift_high l4
  have hS := packed_lane hS hi
  have hA := packed_lane hA hi
  have hB := packed_lane hB hi
  have hC := packed_lane hC hi
  have hT := packed_lane hT hi
  have lt : ∀ {o xs w}, (fl o 1).gives xs w → w < 2 ^ 32 := fun h => AluOp.gives_f32_lt h
  have up : ∀ x, sel i (2 ^ 16 * bits x 0 16) (2 ^ 16 * bits x 16 16) = 2 ^ 16 * bits x (16 * i) 16 := fun x => by rcases two hi with rfl | rfl <;> rfl
  simp only [List.map_cons, List.map_nil, bits_two32 hi (lt hn0) (lt hn1), bits_two32 hi hp0.1 hp1.1, bits_two32 hi (lift_lt _ _) (lift_lt _ _), bits_two32 hi hr0.1 hr1.1, bits_two32 hi h0 h1, up, sg,
    show bits 4591606991553079867 (32 * i) 32 = log2e by rcases two hi with rfl | rfl <;> decide, show bits 4575657222473777152 (32 * i) 32 = MegaMoeEightGpus.one by rcases two hi with rfl | rfl <;> decide] at hS hA hB hC hT
  refine ⟨_, _, _, _, _, _, sel i _ _, _, sel i _ _, _, _, g, gh, u, ua, um, flt_ex ?_ hS, ?_, hA, ?_, hB, hC, hT⟩
  · rcases two hi with rfl | rfl
    · simp only [List.map_cons, List.map_nil, sel, ite_true]; rw [neg_ex (lift_lt _ _) hn0]
    · simp only [List.map_cons, List.map_nil, sel, one_ne_zero, ite_false]; rw [neg_ex (lift_lt _ _) hn1]
  · rcases two hi with rfl | rfl <;> assumption
  · rcases two hi with rfl | rfl <;> assumption
end Lachesis.MegaMoeEightGpus.Num
