import Kernels.AllReduce.Spec

/-! # The two butterfly reductions

A lane gets its own root of the addition tree. At each level we retain the
half containing that lane and use its partners as inputs. This construction
does not require the same answer on two lanes that see a NaN. -/

namespace Lachesis.AllReduce
open Lachesis.Float

private theorem exact_comm (a b : Ex) : a.add .rn b = b.add .rn a := by
  cases a <;> cases b <;> try rfl
  · rename_i s t; cases s <;> cases t <;> rfl
  · rename_i s n d q t r f p
    cases s <;> cases t <;> simp [Ex.add,min_comm,Int.add_comm,Nat.mul_comm]

theorem Plus.comm {x y z : ℕ} (h : Plus x y z) : Plus y x z := by
  let o := AluOp.flt .add f32 1 .rn true false
  have he : o.lanes [y,x] = o.lanes [x,y] := by
    simp only [o,AluOp.lanes,List.map_cons,List.map_nil,Arith.eval]
    congr 2
    apply List.map_congr_left
    intro i _
    rw [exact_comm]
  unfold o at he
  simpa only [Plus,AluOp.gives,AluOp.unspec,AluOp.apply,he] using h

private theorem xor_add {e u v : ℕ} (h : 2^e ∣ u) (hv : v < 2^e) : u ^^^ v = u + v := by
  obtain ⟨a,rfl⟩ := h
  rw [Nat.two_pow_add_eq_or_of_lt hv]
  refine Nat.eq_of_testBit_eq fun i => ?_
  rw [Nat.testBit_xor,Nat.testBit_or,Nat.testBit_two_pow_mul]
  by_cases hi : e ≤ i
  · rw [Nat.testBit_lt_two_pow (hv.trans_le (Nat.pow_le_pow_right (by decide) hi))]; simp
  · simp [hi]

/-- The first lane of the block of size 2^k containing i. -/
private def base (i k : ℕ) : ℕ := 2^k * (i / 2^k)

private theorem level {k i v : ℕ} (hi : i < 32) (hk : k < 5) {a b : ℕ → ℕ}
    (h : ∀ l < 32, Plus (a l) (a (l ^^^ 2^k)) (b l))
    (hb : Folded ((List.range (2^k)).map (fun j => b (base i k + j))) v) :
    Folded ((List.range (2^(k+1))).map (fun j => a (base i (k+1) + j))) v := by
  let u := base i (k+1)
  have h₀ : 2^(k+1) ∣ u := dvd_mul_right ..
  have h₁ : 2^k ∣ u := (pow_dvd_pow 2 (Nat.le_succ _)).trans h₀
  have ht : u + 2^(k+1) ≤ 32 := by
    have hd : 2^(k+1) ∣ 32 := pow_dvd_pow 2 hk
    have hq : i / 2^(k+1) < 32 / 2^(k+1) := by
      rw [Nat.div_lt_iff_lt_mul (by positivity),Nat.div_mul_cancel hd]; exact hi
    have hl := Nat.mul_le_mul_left (2^(k+1)) hq
    rw [Nat.mul_div_cancel' hd,Nat.mul_succ] at hl
    exact hl
  have hw : base i k = u ∨ base i k = u + 2^k := by
    have hd := Nat.div_add_mod (i / 2^k) 2
    rw [Nat.div_div_eq_div_mul,← pow_succ] at hd
    have hm : i / 2^k = 2 * (i / 2^(k+1)) ∨ i / 2^k = 2 * (i / 2^(k+1)) + 1 := by omega
    unfold u base
    rcases hm with hm|hm <;> rw [hm,pow_succ] <;> [left;right] <;> ring
  rw [pow_succ,Nat.mul_two,List.range_add,List.map_append,List.map_map]
  refine Folded.half (by simp) (by simp) ?_ hb
  intro j hj
  simp only [List.length_map,List.length_range] at hj
  have get (g : ℕ → ℕ) : ((List.range (2^k)).map g).getD j 0 = g j := by
    rw [List.getD_eq_getElem _ _ (by simpa using hj),List.getElem_map,List.getElem_range]
  simp only [get,Function.comp_apply]
  change Plus (a (u+j)) (a (u+(2^k+j))) (b (base i k+j))
  have hx : (u+j) ^^^ 2^k = u+(2^k+j) := by
    rw [← xor_add h₁ hj,Nat.xor_assoc,Nat.xor_comm j,xor_add (dvd_refl (2^k)) hj,
      xor_add h₀ (by rw [pow_succ]; omega)]
  rw [pow_succ] at ht
  rcases hw with hw|hw
  · rw [hw]
    rw [← hx]; exact h (u+j) (by omega)
  · rw [hw,Nat.add_assoc u (2^k) j]
    have ht' := h (u+(2^k+j)) (by omega)
    rw [← hx,Nat.xor_assoc,Nat.xor_self,Nat.xor_zero,hx] at ht'
    exact ht'.comm

theorem folded_of_shuffles {a b c d e f : ℕ → ℕ}
    (h16 : ∀ i < 32, Plus (a i) (a (i ^^^ 16)) (b i))
    (h8  : ∀ i < 32, Plus (b i) (b (i ^^^ 8)) (c i))
    (h4  : ∀ i < 32, Plus (c i) (c (i ^^^ 4)) (d i))
    (h2  : ∀ i < 32, Plus (d i) (d (i ^^^ 2)) (e i))
    (h1  : ∀ i < 32, Plus (e i) (e (i ^^^ 1)) (f i))
    (i : ℕ) (hi : i < 32) : Folded ((List.range 32).map a) (f i) := by
  have h := level hi (by decide : 4 < 5) h16 <|
    level hi (by decide : 3 < 5) h8 <|
    level hi (by decide : 2 < 5) h4 <|
    level hi (by decide : 1 < 5) h2 <|
    level hi (by decide : 0 < 5) h1 (v:=f i) (by simpa [base] using Folded.one (a:=f i))
  have he : base i 5 = 0 := by rw [base,show 2^5 = (32:ℕ) by rfl,Nat.div_eq_of_lt hi,Nat.mul_zero]
  simpa only [he,Nat.zero_add,show (2:ℕ)^(4+1)=32 by rfl] using h

end Lachesis.AllReduce
