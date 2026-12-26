import Kernels.MegaMoeEightGpus.NumH

/-! # The first epilogue's arithmetic: 32 numbers, their scale and their bytes

A row's 32 numbers lie in two warps, eight lanes of each, two to a lane; a lane works on two rows at once, `e = 0` and `e = 1`. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace Lachesis.MegaMoeEightGpus.Num
open Lachesis.Float

/-! ## The scale -/

/-! The integer lines, for any sources. -/

theorem add_is {x y z : ℕ} (h : (AluOp.add 32).gives [x, y] z) : z = (x + y) % 2 ^ 32 := beq_iff_eq.1 h
theorem sub_is {x y z : ℕ} (h : (AluOp.sub 32).gives [x, y] z) : z = (((x : ℤ) - y) % 2 ^ 32).toNat := beq_iff_eq.1 h
theorem lt_is {x y z : ℕ} (h : (AluOp.setp .lt 32 false).gives [x, y] z) (hx : x < 2 ^ 32) (hy : y < 2 ^ 32) : z = if x < y then 1 else 0 := by
  rw [show z = if (Cmp.lt.on 32 false x y) = true then 1 else 0 from beq_iff_eq.1 h]
  simp only [Cmp.on, Cmp.test, Bool.false_eq_true, ite_false, decide_eq_true_eq, Nat.cast_lt]
  rw [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy]
theorem shr_is {x n z : ℕ} (h : (AluOp.shr 32 false).gives [x, n] z) (hx : x < 2 ^ 32) (hn : n < 32) : z = x / 2 ^ n := by
  rw [show z = (x % 2 ^ 32) >>> Nat.min (n % 2 ^ 32) 32 from beq_iff_eq.1 h, Nat.mod_eq_of_lt (show n < 2 ^ 32 by omega), show Nat.min n 32 = n from Nat.min_eq_left hn.le, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt hx]
theorem shl_is {x n z : ℕ} (h : (AluOp.shl 32).gives [x, n] z) (hn : n < 32) : z = x * 2 ^ n % 2 ^ 32 := by
  rw [show z = (x <<< Nat.min (n % 2 ^ 32) 32) % 2 ^ 32 from beq_iff_eq.1 h, Nat.mod_eq_of_lt (show n < 2 ^ 32 by omega), show Nat.min n 32 = n from Nat.min_eq_left hn.le, Nat.shiftLeft_eq]
theorem selp_is {x y p z : ℕ} (h : AluOp.selp.gives [x, y, p] z) : z = if p = 0 then y else x := beq_iff_eq.1 h

/-! On plain numbers, a step at a time, since the kernel of Lean is slow at them together. -/

theorem scale_code {m a : ℕ} (hm : m ≤ 2139095040) (e1 : a = (m + 2097151) % 2 ^ 32) : a / 2 ^ 23 ≤ 255 ∧ (m + (2 ^ 23 - 1) - 0x600000) % 2 ^ 32 = a := by omega
theorem scale_low {a : ℕ} : a < 947912704 ↔ a / 2 ^ 23 < 113 := by omega
theorem scale_pick {q c k s : ℕ} (hq : q ≤ 255) (hc : c = 113) (e2 : k = (q + 4294967288) % 2 ^ 32) (e : s = if q < c then 105 else k) : s = max q c - 8 := by split at e <;> omega
theorem scale_factor {s l f : ℕ} (hs : s ≤ 247) (e6 : l = s * 2 ^ 23 % 2 ^ 32) (e7 : f = (((2130706432 : ℕ) - (l : ℤ)) % 2 ^ 32).toNat) : f = 2 ^ 23 * (254 - s) := by omega

/-- **The scale from the largest magnitude, and the factor that undoes it** (3907 to 3920). -/
theorem scale_is {m a p h k s l f : ℕ} (hm : m ≤ top) (h1 : (AluOp.add 32).gives [m, 2097151] a) (h2 : (AluOp.setp .lt 32 false).gives [a, 947912704] p) (h3 : (AluOp.shr 32 false).gives [a, 23] h) (h4 : (AluOp.add 32).gives [h, 4294967288] k)
    (h5 : AluOp.selp.gives [105, k, p] s) (h6 : (AluOp.shl 32).gives [s, 23] l) (h7 : (AluOp.sub 32).gives [2130706432, l] f) : s = scaleOf m ∧ f = 2 ^ 23 * (254 - scaleOf m) ∧ scaleOf m < 256 := by
  have e1 := add_is h1
  have lt : a < 2 ^ 32 := by rw [e1]; exact Nat.mod_lt _ (by decide)
  obtain ⟨hq, ha⟩ := scale_code hm e1
  have e3 := shr_is h3 lt (by decide)
  have e5 : s = if a / 2 ^ 23 < 113 then 105 else k := by
    rw [selp_is h5, lt_is h2 lt (by decide)]
    by_cases c : a < 947912704
    · rw [ite_eq_left c, ite_eq_right one_ne_zero, ite_eq_left (scale_low.1 c)]
    · rw [ite_eq_right c, ite_eq_left rfl, ite_eq_right (mt scale_low.2 c)]
  have e : s = scaleOf m := by
    unfold scaleOf
    rw [ha]
    exact scale_pick hq rfl (by rw [← e3]; exact add_is h4) e5
  have hs : scaleOf m ≤ 247 := by unfold scaleOf; rw [ha]; generalize a / 2 ^ 23 = q at hq; omega
  subst e
  exact ⟨rfl, scale_factor hs (shl_is h6 (by decide)) (sub_is h7), by omega⟩

/-- **Two numbers by their factors, as bytes.** -/
theorem bytes_two {T f0 f1 F M K : ℕ} (h0 : f0 < 2 ^ 32) (h1 : f1 < 2 ^ 32) (hF : (AluOp.pack 32).gives [f0, f1] F) (hM : (fl .mul 2).gives [T, F] M) (hK : toFp8.gives [bits M 32 32, bits M 0 32] K) {i : ℕ} (hi : i < 2) :
    ∃ b, Times (bits T (32 * i) 32) (sel i f0 f1) b ∧ ToFp8 b (bits K (8 * i) 8) := by
  obtain rfl := pack_is hF
  have hK := convert_two (by decide) hK hi
  have hM := packed_lane hM hi
  simp only [List.map_cons, List.map_nil, bits_two32 hi h0 h1] at hM
  refine ⟨_, hM, ?_⟩
  rcases two hi with rfl | rfl <;> exact hK

/-- Byte `2 y + i` of the word that a lane stores is byte `i` of its `y`th two. -/
theorem word_byte {K K' Z : ℕ} (h : (AluOp.pack 16).gives [K, K'] Z) {y i : ℕ} (hy : y < 2) (hi : i < 2) : bits Z (8 * (2 * y + i)) 8 = bits (sel y K K') (8 * i) 8 := by
  rw [show Z = K % 2 ^ 16 + 2 ^ 16 * (K' % 2 ^ 16) from beq_iff_eq.1 h]
  unfold bits sel
  rcases two hy with rfl | rfl <;> rcases two hi with rfl | rfl <;> simp only [ite_true, one_ne_zero, ite_false] <;> omega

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
theorem Tops.start {a : ℕ → ℕ} {j j' : ℕ} (hj : a j < 2 ^ 32) (hj' : a j' < 2 ^ 32) {b v b' v' : ℕ} (h1 : Magnitude f32 (a j) b) (h2 : Larger b 0 v) (h3 : Magnitude f32 (a j') b') (h4 : Larger v b' v') : Tops a (fun x => x = j ∨ x = j') v' := by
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
theorem inner_of {g u z : List ℕ} {w m : ℕ} {a : ℕ → ℕ} (hw : ∀ j < 32, Activated (g.getD j 0) (u.getD j 0) w (a j)) (ha : ∀ j < 32, a j < 2 ^ 32) (hm : Tops a (· < 32) m) (hz : z.length = 32) (hb : ∀ j < 32, ∃ b, Times (a j) (2 ^ 23 * (254 - scaleOf m)) b ∧ ToFp8 b (z.getD j 0)) : Inner g u w z (scaleOf m) := by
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
  have len : as.length = 32 := by simp [as]
  clear_value as
  refine ⟨as, m, len, fun i hi => ?_, h1, rfl, hz, fun i hi => ?_⟩
  · rw [get i hi]; exact hw i hi
  · rw [get i hi]; exact hb i hi

end Lachesis.MegaMoeEightGpus.Num
