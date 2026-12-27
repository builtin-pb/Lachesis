import Kernels.DeepSeekRouter.Spec
import Kernels.Adam.Output.Round

/-! # Halving a finite logit

The input to tanh is exact except at the two lowest exponent fields, where it
is zero. There is no magnitude bound on a regular logit. -/

namespace Lachesis.Router.Numeric
open Lachesis.Float

set_option maxRecDepth 4096

private theorem mag_half (s : Bool) {n e : Nat} (hn : 2^23 ≤ n) (hh : n < 2^24) :
    f32.mag .rn s true (n*2^23) 1 ((e:ℤ)-150+(-24)) =
      if e ≤ 1 then 0 else (e-2)*2^23 + n := by
  have hz : n*2^23 ≠ 0 := by omega
  have hlo : 2^46 ≤ n*2^23 := by omega
  have hlog : (n*2^23).log2 = 46 := by
    have hl := (Nat.le_log2 hz).mpr hlo
    have ht : ¬47 ≤ (n*2^23).log2 := fun h => (show n*2^23 < 2^47 by omega).not_ge ((Nat.le_log2 hz).mp h)
    omega
  have hr : Mode.rn.rint s (n*2^23) 1 (-23) = n := by
    simp only [Mode.rint,show (-23:ℤ).toNat = 0 from rfl,show (-(-23:ℤ)).toNat = 23 from rfl,
      pow_zero,mul_one,one_mul,Nat.mul_div_cancel _ (Nat.two_pow_pos _),
      Nat.mul_mod_left,bne_self_eq_false,Bool.false_and,Bool.toNat_false,add_zero]
  have hk : ∀ q : ℤ, q - ((46:Nat)+q) + (23:Nat) = -23 := by intros; omega
  simp only [Fmt.mag,show f32.fracWidth = 23 from rfl,show f32.exponentBias = 127 from rfl,
    show (1:Nat).log2 = 0 from rfl,hlog,pow_zero,mul_one,one_mul,hlo.not_gt,↓reduceIte,
    Nat.cast_zero,sub_zero,hk,hr,Bool.true_and,decide_eq_true_eq]
  split_ifs <;> omega

private theorem half_word {x a n : Nat} {s : Bool} {q : ℤ}
    (h : Times x 0x3f000000 a) (hx : f32.ex true x = .num s n 1 q) {r : Nat}
    (hr : (if n*2^23 = 0 then 0 else f32.mag .rn s true (n*2^23) 1 (q+(-24))) = r)
    (hm : r ≤ f32.maxFin) : a = f32.sign s + r := by
  apply (AluOp.gives_flt_some (o:=.mul) (f:=f32) (m:=.rn) (ftz:=true) (sat:=false)
    (xs:=[x,0x3f000000]) (r:=f32.sign s + r) ?_).mp h
  simp only [Bool.false_eq_true,↓reduceIte,List.map_cons,List.map_nil,Arith.eval,hx,
    show f32.ex true 0x3f000000 = .num false (2^23) 1 (-24) from rfl,
    Ex.mul,Bool.bne_false,mul_one,Fmt.round,hr,hm,show f32.low = 0 from rfl,pow_zero,Option.map_id']

private theorem sign_zero (s : Bool) :
    (f32.ex false (f32.sign s)).fin = true ∧ value (f32.sign s) = 0 := by
  simp only [value,show f32.ex false (f32.sign s) = .num s 0 1 (-149) by cases s <;> rfl]
  exact ⟨rfl,by simp [Ex.toRat]⟩

theorem half {x a : Nat} (h : Times x 0x3f000000 a) (hf : (f32.ex false x).fin = true) :
    (f32.ex false a).fin = true ∧ (value a = value x / 2 ∨ value a = 0 ∧ |value x| ≤ 1/2^125) := by
  let b := x % 2^31
  have hb : b < 255*2^23 := f32_magnitude hf
  have ht := (f32_flush hf).2
  by_cases hl : b < 2^23
  · rw [ite_eq_left hl] at ht
    obtain ⟨⟨s,hs⟩,hlow⟩ := ht
    rw [half_word h hs (r:=0) (by rfl) (Nat.zero_le _),Nat.add_zero]
    exact ⟨(sign_zero s).1,.inr ⟨(sign_zero s).2,le_trans hlow.le (by norm_num)⟩⟩
  rw [ite_eq_right hl] at ht
  obtain ⟨s,-,-,he⟩ := f32_raw (b:=b) rfl hb
  let e := b/2^23
  let n := 2^23+b%2^23
  have hn : 2^23 ≤ n := by unfold n; omega
  have hh : n < 2^24 := by unfold n; omega
  have hp : 1 ≤ e := by unfold e; omega
  have he' : f32.ex false x = .num s n 1 ((e:ℤ)-150) := by
    simpa only [ite_eq_right (show b/2^23 ≠ 0 by omega),max_eq_left (show 1 ≤ b/2^23 from hp)] using he
  rw [he'] at ht
  have hr := mag_half (e:=e) s hn hh
  have hz : n*2^23 ≠ 0 := by omega
  rw [half_word h ht ((ite_eq_right hz).trans hr) (by
    change _ ≤ 2139095039
    unfold e n
    split <;> omega)]
  split
  next hle =>
    rw [Nat.add_zero]
    refine ⟨(sign_zero s).1,.inr ⟨(sign_zero s).2,?_⟩⟩
    rw [value,he',num_abs,show e = 1 by omega]
    have : (n:ℝ) < 2^24 := by exact_mod_cast hh
    norm_num
    linarith
  next hgt =>
    have he₁ := Fmt.ex_fields (f:=f32) (x:=f32.sign s + ((e-2)*2^23+n)) (s:=s)
      (e:=e-1) (r:=b%2^23) (.inr (.inr rfl))
      (by change e-1 < 255; unfold e; omega) (by change b%2^23 < 2^23; omega)
      (by
        change (f32.sign s + ((e-2)*2^23+n))%2^32 = _ + ((e-1)*2^23+b%2^23)
        have : f32.sign s ≤ 2^31 := by cases s <;> decide
        unfold n e
        omega)
    simp only [show f32.exponentBias = 127 from rfl,show f32.fracWidth = 23 from rfl,
      ite_eq_right (show e - 1 ≠ 0 by omega),max_eq_left (show 1 ≤ e - 1 by omega)] at he₁
    rw [he₁]
    refine ⟨rfl,.inl ?_⟩
    rw [value,value,he',he₁,num_value,num_value]
    unfold n
    rw [show ((↑(e-1:Nat):ℤ) - (127:Nat) - (23:Nat)) = (e:ℤ)-150-1 by omega,zpow_sub₀ (by norm_num : (2:ℝ) ≠ 0),zpow_one]
    ring

end Lachesis.Router.Numeric
