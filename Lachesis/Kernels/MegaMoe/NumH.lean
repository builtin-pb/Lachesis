import Kernels.MegaMoe.NumG

/-! # The epilogue's arithmetic: 32 numbers and their scale -/

namespace Lachesis.MegaMoe.Num
open Lachesis.Float

set_option maxRecDepth 100000

/-- The bf16 number in the lower half of a register, and in the upper, as an f32. -/
def lowUp (g : ℕ) : ℕ := g % 2 ^ 16 * 2 ^ 16
def highUp (g : ℕ) : ℕ := g / 2 ^ 16 % 2 ^ 16 * 2 ^ 16
/-- One of two. -/
def sel (i a b : ℕ) : ℕ := if i = 0 then a else b

theorem cat_bits {i a b : ℕ} (hi : i < 2) (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) : bits (cat 32 b a) (32 * i) 32 = sel i a b := bits_cat hi ha hb
theorem up_lt (g : ℕ) : lowUp g < 2 ^ 32 ∧ highUp g < 2 ^ 32 := by unfold lowUp highUp; omega

/-- A conversion of two numbers, and one operation on two pairs of numbers. -/
def Conv2 (f : Fmt) (sf : Bool) (y x w : ℕ) : Prop := (AluOp.fcvt (.flt f32) f 2 1 .rn false false sf).gives [y, x] w
def Two (o : Arith) (xs : List ℕ) (w : ℕ) : Prop := (AluOp.flt o f32 2 .rn false false).gives xs w
def One1 (o : Arith) (xs : List ℕ) (w : ℕ) : Prop := (AluOp.flt o f32 1 .rn false false).gives xs w

/-- **What a lane makes of two gates, two values and two weights**, register by register. -/
structure Makes (x0 x1 v0 v1 w0 w1 T : ℕ) : Prop where
  ex : ∃ G U n0 n1 S p0 p1 A r0 r1 B Cc, Conv2 bf16 false x1 x0 G ∧ Conv2 bf16 false v1 v0 U ∧ One1 .neg [lowUp G] n0 ∧ One1 .neg [highUp G] n1 ∧ Two .mul [cat 32 n1 n0, 4591606991553079867] S ∧
    Holds .ex2 true [bits S 0 32] p0 ∧ Holds .ex2 true [bits S 32 32] p1 ∧ Two .add [4575657222473777152, cat 32 p1 p0] A ∧ Holds .rcp true [bits A 0 32] r0 ∧ Holds .rcp true [bits A 32 32] r1 ∧
    Two .mul [cat 32 (highUp G) (lowUp G), cat 32 r1 r0] B ∧ Two .mul [B, cat 32 (highUp U) (lowUp U)] Cc ∧ Two .mul [Cc, cat 32 w1 w0] T

theorem Makes.act {x0 x1 v0 v1 w0 w1 T : ℕ} (h : Makes x0 x1 v0 v1 w0 w1 T) (h0 : w0 < 2 ^ 32) (h1 : w1 < 2 ^ 32) {i : ℕ} (hi : i < 2) : Activated (sel i x0 x1) (sel i v0 v1) (sel i w0 w1) (bits T (32 * i) 32) := by
  obtain ⟨G, U, n0, n1, S, p0, p1, A, r0, r1, B, Cc, hG, hU, hn0, hn1, hS, hp0, hp1, hA, hr0, hr1, hB, hC, hT⟩ := h
  have bb : AluOp.bounded bf16 = true := by decide
  obtain ⟨g0, g1⟩ := convert_two bb rfl hG
  obtain ⟨u0, u1⟩ := convert_two bb rfl hU
  have lt : ∀ {o xs w}, One1 o xs w → w < 2 ^ 32 := fun h => AluOp.gives_f32_lt h
  obtain ⟨l1, l2⟩ := up_lt G
  obtain ⟨l3, l4⟩ := up_lt U
  have hS := packed_lane hS hi
  have hA := packed_lane hA hi
  have hB := packed_lane hB hi
  have hC := packed_lane hC hi
  have hT := packed_lane hT hi
  simp only [List.map_cons, List.map_nil, cat_bits hi (lt hn0) (lt hn1), cat_bits hi hp0.1 hp1.1, cat_bits hi l1 l2, cat_bits hi hr0.1 hr1.1, cat_bits hi l3 l4, cat_bits hi h0 h1] at hS hA hB hC hT
  have e1 : bits 4591606991553079867 (32 * i) 32 = log2e := by rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> decide
  have e2 : bits 4575657222473777152 (32 * i) 32 = MegaMoe.one := by rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> decide
  rw [e1] at hS; rw [e2] at hA
  refine ⟨sel i (bits G 0 16) (bits G 16 16), sel i (lowUp G) (highUp G), sel i (bits U 0 16) (bits U 16 16), sel i (lowUp U) (highUp U), _, sel i p0 p1, _, sel i r0 r1, _, _, ?_, ?_, ?_, ?_, flt_ex ?_ hS, ?_, hA, ?_, hB, hC, hT⟩
  all_goals rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
  · exact g0
  · exact g1
  · have := widen_shift (x := bits G 0 16) (Nat.mod_lt _ (by decide)); unfold bits at this ⊢; simpa [sel, lowUp] using this
  · exact widen_shift (x := bits G 16 16) (Nat.mod_lt _ (by decide))
  · exact u0
  · exact u1
  · have := widen_shift (x := bits U 0 16) (Nat.mod_lt _ (by decide)); unfold bits at this ⊢; simpa [sel, lowUp] using this
  · exact widen_shift (x := bits U 16 16) (Nat.mod_lt _ (by decide))
  · simp only [List.map_cons, List.map_nil, sel, ite_true]; rw [neg_ex l1 hn0]
  · simp only [List.map_cons, List.map_nil, sel, one_ne_zero, ite_false]; rw [neg_ex l2 hn1]
  · exact hp0
  · exact hp1
  · exact hr0
  · exact hr1

/-! ## The scale -/

/-- The scale as the kernel reckons it from the largest magnitude, and the factor that undoes it. -/
def scal (m : ℕ) : ℕ := if (m + 2097151) % 2 ^ 32 < 947912704 then 105 else ((m + 2097151) % 2 ^ 32 / 2 ^ 23 + 4294967288) % 2 ^ 32
theorem scal_is {m : ℕ} (h : m ≤ top) : scal m = scaleOf m ∧ scaleOf m ≤ 254 := by
  unfold scal scaleOf top at *
  rw [show (m + (2 ^ 23 - 1) - 0x600000) = m + 2097151 by omega, Nat.mod_eq_of_lt (show m + 2097151 < 2 ^ 32 by omega)]
  split <;> omega
def fact (s : ℕ) : ℕ := 2 ^ 23 * (254 - s)
theorem fact_lt (s : ℕ) : fact s < 2 ^ 32 := by unfold fact; omega

/-- **What a lane makes of two numbers and their scales**: two bytes. -/
theorem bytes_two {T q0 q1 M K : ℕ} (h0 : q0 < 2 ^ 32) (h1 : q1 < 2 ^ 32) (hM : Two .mul [T, cat 32 q1 q0] M) (hK : Conv2 e4m3 true (bits M 32 32) (bits M 0 32) K) {i : ℕ} (hi : i < 2) :
    ∃ b, Times (bits T (32 * i) 32) (sel i q0 q1) b ∧ ToFp8 b (bits K (8 * i) 8) := by
  obtain ⟨k0, k1⟩ := convert_two (by decide) rfl hK
  have hM := packed_lane hM hi
  simp only [List.map_cons, List.map_nil, cat_bits hi h0 h1] at hM
  refine ⟨_, hM, ?_⟩
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
  · exact k0
  · exact k1

/-! ## The largest of 32 -/

/-- `m` is the largest magnitude's code among the numbers `a j`, `j` in `S`; 0 if none. -/
def Tops (a : ℕ → ℕ) (S : ℕ → Prop) (m : ℕ) : Prop := (∀ j, S j → mag (a j) ≤ m) ∧ (m = 0 ∨ ∃ j, S j ∧ m = mag (a j))
theorem Tops.le {a : ℕ → ℕ} {S : ℕ → Prop} {m : ℕ} (h : Tops a S m) : m ≤ top := by
  rcases h.2 with rfl | ⟨j, -, rfl⟩ <;> [exact Nat.zero_le _; exact mag_le _]
theorem Tops.both {a : ℕ → ℕ} {S S' : ℕ → Prop} {m m' v : ℕ} (h : Tops a S m) (h' : Tops a S' m') (hv : Larger m m' v) : Tops a (fun j => S j ∨ S' j) v := by
  have e := (larger_iff h.le (.inl (h'.le.trans_lt (by decide)))).1 hv
  rw [ite_eq_left h'.le] at e
  subst e
  refine ⟨fun j hj => ?_, ?_⟩
  · rcases hj with hj | hj
    · exact (h.1 j hj).trans (le_max_left _ _)
    · exact (h'.1 j hj).trans (le_max_right _ _)
  · rcases le_total m m' with h1 | h1
    · rw [max_eq_right h1]; exact h'.2.imp id fun ⟨j, h2, h3⟩ => ⟨j, .inr h2, h3⟩
    · rw [max_eq_left h1]; exact h.2.imp id fun ⟨j, h2, h3⟩ => ⟨j, .inl h2, h3⟩
theorem Tops.same {a : ℕ → ℕ} {S S' : ℕ → Prop} {m : ℕ} (h : Tops a S m) (e : ∀ j, S j ↔ S' j) : Tops a S' m := ⟨fun j hj => h.1 j ((e j).2 hj), h.2.imp id fun ⟨j, h2, h3⟩ => ⟨j, (e j).1 h2, h3⟩⟩
theorem Tops.one {a : ℕ → ℕ} {S S' : ℕ → Prop} {m m' : ℕ} (h : Tops a S m) (h' : Tops a S' m') (e : ∀ j, S j ↔ S' j) : m = m' := by
  have key : ∀ {S S' : ℕ → Prop} {m m' : ℕ}, Tops a S m → Tops a S' m' → (∀ j, S j ↔ S' j) → m ≤ m' := fun {S S' m m'} h h' e => by
    rcases h.2 with rfl | ⟨j, h1, rfl⟩ <;> [exact Nat.zero_le _; exact h'.1 j ((e j).1 h1)]
  exact Nat.le_antisymm (key h h' e) (key h' h fun j => (e j).symm)
/-- A lane's two numbers, against zero. -/
theorem Tops.start {a : ℕ → ℕ} {j j' : ℕ} (hj : a j < 2 ^ 32) (hj' : a j' < 2 ^ 32) {b v b' v' : ℕ} (h1 : Magnitude (a j) b) (h2 : Larger b 0 v) (h3 : Magnitude (a j') b') (h4 : Larger v b' v') : Tops a (fun x => x = j ∨ x = j') v' := by
  have e1 := first_mag hj h1 h2
  subst e1
  have e2 := (larger_mag (mag_le _) hj' h3).1 h4
  subst e2
  refine ⟨?_, ?_⟩
  · rintro x (rfl | rfl)
    · exact le_max_left _ _
    · exact le_max_right _ _
  · rcases le_total (mag (a j)) (mag (a j')) with h | h
    · rw [max_eq_right h]; exact .inr ⟨_, .inr rfl, rfl⟩
    · rw [max_eq_left h]; exact .inr ⟨_, .inl rfl, rfl⟩

/-- **32 numbers so made, their scale and their bytes are as the layer asks.** -/
theorem inner_of {g u z : List ℕ} {w m : ℕ} {a : ℕ → ℕ} (hw : ∀ j < 32, Activated (g.getD j 0) (u.getD j 0) w (a j)) (ha : ∀ j < 32, a j < 2 ^ 32) (hm : Tops a (· < 32) m) (hz : z.length = 32) (hb : ∀ j < 32, ∃ b, Times (a j) (fact (scaleOf m)) b ∧ ToFp8 b (z.getD j 0)) : Inner g u w z (scaleOf m) := by
  let as := (List.range 32).map a
  have get : ∀ j < 32, as.getD j 0 = a j := fun j hj => by simp [as, List.getD_eq_getElem?_getD, hj]
  obtain ⟨h1, -⟩ := largest_of (as := as) fun x hx => by obtain ⟨j, h2, rfl⟩ := List.mem_map.1 hx; exact ha j (List.mem_range.1 h2)
  have e : (as.map mag).foldr max 0 = m := by
    have h2 : ∀ l : List ℕ, (∀ x ∈ l, x ≤ l.foldr max 0) ∧ (l.foldr max 0 = 0 ∨ l.foldr max 0 ∈ l) := fun l => by
      induction l with
      | nil => simp
      | cons x l ih =>
        rw [List.foldr_cons]
        refine ⟨fun y hy => ?_, ?_⟩
        · rcases List.mem_cons.1 hy with rfl | hy
          · exact le_max_left _ _
          · exact (ih.1 y hy).trans (le_max_right _ _)
        · rcases le_total x (l.foldr max 0) with h | h
          · rw [max_eq_right h]; exact ih.2.imp id fun h => .tail _ h
          · rw [max_eq_left h]; exact .inr (.head _)
    refine Tops.one (a := a) (S := (· < 32)) ⟨fun j hj => (h2 _).1 _ (List.mem_map.2 ⟨_, List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩, rfl⟩), (h2 _).2.imp id fun h => ?_⟩ hm fun _ => Iff.rfl
    obtain ⟨y, h3, h4⟩ := List.mem_map.1 h
    obtain ⟨j, h5, rfl⟩ := List.mem_map.1 h3
    exact ⟨j, List.mem_range.1 h5, h4.symm⟩
  rw [e] at h1
  exact ⟨as, m, by simp [as], fun i hi => by rw [get i hi]; exact hw i hi, h1, rfl, hz, fun i hi => by rw [get i hi]; exact hb i hi⟩
end Lachesis.MegaMoe.Num
#print axioms Lachesis.MegaMoe.Num.inner_of
#print axioms Lachesis.MegaMoe.Num.Makes.act
