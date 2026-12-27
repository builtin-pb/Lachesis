import Kernels.AllReduce.BoundRound

/-! # Accumulating errors in the additions of nonnegative targets

A parallel level costs a single relative charge against the target. The
absolute charge from flushing small numbers tallies the additions. -/

namespace Lachesis.AllReduce.Bound
open Lachesis.Float Lachesis.Adam Finset
set_option maxRecDepth 4096

structure Near (a b : ℝ) (w : ℕ) (x : ℝ) : Prop where
  fin : (f32.ex false w).fin = true
  pos : 0 ≤ x
  err : |real32 w - x| ≤ a * x / 2^24 + b / 2^126

theorem Near.zero {a b : ℝ} (hb : 0 ≤ b) : Near a b 0 0 :=
  ⟨Bound.zero.1,le_rfl,by rw [Bound.zero.2,sub_zero,abs_zero,mul_zero,zero_div]; positivity⟩

theorem Near.mono {a b c d : ℝ} {w : ℕ} {x : ℝ}
    (h : Near a b w x) (hac : a ≤ c) (hbd : b ≤ d) : Near c d w x :=
  ⟨h.fin,h.pos,h.err.trans (by have := h.pos; gcongr)⟩

theorem Near.plus {a b d x y : ℝ} {s t v : ℕ}
    (hs : Near a b s x) (ht : Near a d t y)
    (hp : Plus s t v) (ha : a ≤ 32) (hb : b + d ≤ 2^20)
    (hxy : x + y ≤ 2^115) : Near (a + 1.25) (b + d + 7) v (x + y) := by
  have h₀ := add_nonneg hs.pos ht.pos
  have h₁ : |(real32 s + real32 t) - (x+y)| ≤ a * (x+y) / 2^24 + (b+d) / 2^126 := by
    rw [add_sub_add_comm]
    exact (abs_add_le _ _).trans (by linarith only [hs.err,ht.err])
  have h₂ : |real32 s + real32 t| ≤ x+y + 32 * (x+y) / 2^24 + 2^20 / 2^126 := by
    have h := abs_sub_abs_le_abs_sub (real32 s + real32 t) (x+y)
    rw [abs_of_nonneg h₀] at h
    linarith only [h,h₁,mul_le_mul_of_nonneg_right ha h₀,hb]
  obtain ⟨hf,he⟩ := add hp hs.fin ht.fin (by linarith only [h₂,hxy])
  refine ⟨hf,h₀,(abs_sub_le _ (real32 s + real32 t) _).trans ?_⟩
  linarith only [he,h₁,h₂,h₀]

private theorem folded_aux {ws : List ℕ} {v k : ℕ} {a b : ℝ} {x : ℕ → ℝ}
    (hf : Folded ws v) (hn : ws.length = 2^k)
    (hx : ∀ i < ws.length, Near a b (ws.getD i 0) (x i))
    (ha : a + k * 1.25 ≤ 32) (hb : (b + 7) * ws.length ≤ 2^20)
    (hs : ∑ i ∈ range ws.length, x i ≤ 2^115) :
    Near (a + k*1.25) ((b + 7) * ws.length) v (∑ i ∈ range ws.length, x i) := by
  induction hf generalizing a b x k with
  | @one w =>
    have eq : k = 0 := by
      cases k with
      | zero => rfl
      | succ k => rw [pow_succ] at hn; simp only [List.length_singleton] at hn; omega
    subst k
    simpa using (hx 0 (by simp)).mono le_rfl (show b ≤ b+7 by linarith)
  | @half as bs cs v hab hca hp _ ih =>
    rw [List.length_append,← hab] at hn hx hs hb ⊢
    cases k with
    | zero => rw [pow_zero] at hn; omega
    | succ k =>
      rw [pow_succ] at hn
      have he : cs.length = 2^k := by omega
      let z := fun i => x i + x (as.length + i)
      have hz : ∑ i ∈ range cs.length, z i = ∑ i ∈ range (as.length + as.length), x i := by
        rw [hca,sum_range_add,← sum_add_distrib]
      rw [← hz] at hs ⊢
      have pos (i) (hi : i ∈ range cs.length) : 0 ≤ z i := by
        rw [mem_range] at hi
        exact add_nonneg (hx i (by omega)).pos (hx (as.length+i) (by omega)).pos
      have next (i) (hi : i < cs.length) : Near (a + 1.25) (b+b+7) (cs.getD i 0) (z i) := by
        have u := hx i (by omega)
        have w := hx (as.length+i) (by omega)
        rw [List.getD_eq_getElem _ _ (by rw [List.length_append]; omega),
          List.getElem_append_left (by omega),← List.getD_eq_getElem] at u
        rw [List.getD_eq_getElem _ _ (by rw [List.length_append]; omega),
          List.getElem_append_right (by omega),
          ← List.getD_eq_getElem,Nat.add_sub_cancel_left] at w
        have h₀ : a ≤ 32 := by push_cast at ha; linarith only [ha,Nat.cast_nonneg (α:=ℝ) k]
        have h₁ : b + b ≤ 2^20 := by
          by_cases h : 0 ≤ b + 7
          · have hl : (2:ℝ) ≤ ↑(as.length + as.length) := by
              exact_mod_cast (show 2 ≤ as.length + as.length by have : 0 < (2:ℕ)^k := pow_pos (by decide) k; omega)
            linarith only [hb,mul_le_mul_of_nonneg_left hl h]
          · linarith only [h]
        exact u.plus w (hp i (by omega)) h₀ h₁
          ((single_le_sum pos (mem_range.mpr hi)).trans hs)
      have hr := ih he next (by push_cast at ha; linarith only [ha]) (by rw [hca]; push_cast at hb; linarith only [hb]) hs
      rw [show a + ↑(k+1)*1.25 = a+1.25 + (k:ℝ)*1.25 by push_cast; ring,
        show (b+7) * ↑(as.length + as.length) = (b+b+7+7) * (cs.length:ℝ) by rw [hca]; push_cast; ring]
      exact hr

theorem folded {ws : ℕ → ℕ} {v : ℕ} {a b : ℝ} {x : ℕ → ℝ}
    (hf : Folded ((List.range 32).map ws) v)
    (hx : ∀ i < 32, Near a b (ws i) (x i))
    (ha : a + 6.25 ≤ 32) (hb : (b+7)*32 ≤ 2^20)
    (hs : ∑ i ∈ range 32, x i ≤ 2^115) :
    Near (a + 6.25) ((b + 7)*32) v (∑ i ∈ range 32, x i) := by
  have e : ((List.range 32).map ws).length = 2^5 := by simp
  have h := folded_aux (x:=x) (a:=a) (b:=b) hf e
  simp only [List.length_map,List.length_range,Nat.cast_ofNat,show (5:ℝ)*1.25 = 6.25 by norm_num] at h
  exact h (fun i hi => by
    rw [List.getD_eq_getElem _ _ (by simpa using hi),List.getElem_map,List.getElem_range]
    exact hx i hi) ha hb hs

end Lachesis.AllReduce.Bound
