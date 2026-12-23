import Proofs.Kit.Value.Round.Flush
import Proofs.Kit.Value.Round.Enclose

/-!
# Distance in representable steps

A step up has the size of the lower word's grid unit. Even at a carry
both endpoints decode using that grid. Two steps compose with the
slight growth in the unit paid for explicitly. At a change of sign
both words are subnormal or zero and the result is flushed.
-/

namespace Lachesis.Float

local notation "v[" x "]" => (Ex.toRat (Fmt.ex f32 false x) : ℝ)

variable {a b c r k : Nat}

private theorem pos_word (hb : b < 255*2^23) :
    f32.ex false b = .num false ((if b/2^23 = 0 then 0 else 2^23) + b%2^23) 1
        ((max (b/2^23) 1 : Nat) - (150:ℤ)) := by
  obtain ⟨s,hw,-,he⟩ := f32_raw (Nat.mod_eq_of_lt (by omega : b < 2^31)) hb
  have : s = false := by
    cases s
    · rfl
    rw [show f32.sign true = 2^31 from rfl] at hw
    omega
  rwa [this] at he

private theorem pos_value (hb : b < 255*2^23) :
    0 ≤ v[b] ∧ (0 < b → 0 < v[b]) := by
  rw [pos_word hb,num_value]
  simp only [Bool.false_eq_true,↓reduceIte,one_mul,Nat.cast_one,div_one]
  refine ⟨by positivity,fun h => mul_pos ?_ (by positivity)⟩
  apply Nat.cast_pos.mpr
  split <;> omega

private theorem value_parts (hb : r % 2^31 = b) (ht : b < 255*2^23) :
    (f32.ex false r).fin = true ∧ ∃ s : Bool, f32.ord r = (if s then -(b : ℤ) else (b:ℤ)) ∧
      v[r] = (if s then -v[b] else v[b]) := by
  obtain ⟨s,-,h,e⟩ := f32_raw hb ht
  refine ⟨by rw [e]; rfl,s,h,?_⟩
  rw [e,pos_word ht,num_value,num_value]
  cases s <;> simp

private theorem upper_neighbor {L : ℤ} {n : Nat}
    (hl : -126 ≤ L) (hn : n < 2^24) (hlo : -126 < L → 2^23 ≤ n)
    (henc : ((L+127-1)*2^23 + ((n+1:Nat):ℤ)).toNat = b+1) (hb : b+1 < 255*2^23) :
    v[b+1] = ((n:ℝ)+1) * 2^(L-23) := by
  have h := Fmt.ex_place (f := f32) (.inr (.inr rfl)) false (L := L) (r := n+1)
  simp only [show f32.exponentBias = 127 from rfl,show f32.fracWidth = 23 from rfl,
    show f32.maxFin = 2139095039 from rfl,show f32.sign false = 0 by rfl,Nat.cast_ofNat,zero_add,
    Bool.false_eq_true,↓reduceIte,one_mul] at h
  rw [henc,Nat.cast_add (R := ℝ),Nat.cast_one] at h
  exact (h (by omega) (by omega) (by omega) (by omega)).2

private theorem adjacent (hb : b+1 < 255*2^23) :
    v[b] ≤ v[b+1] ∧ v[b+1] - v[b] ≤ v[b] / 2^23 + 1 / 2^149 := by
  let L := (max (b/2^23) 1 : Nat) - (127:ℤ)
  let n := (if b/2^23 = 0 then 0 else 2^23) + b%2^23
  have hl : -126 ≤ L := by unfold L; omega
  have hn : n < 2^24 := by unfold n; split <;> omega
  have hlo : -126 < L → 2^23 ≤ n := by unfold L n; split <;> omega
  have hv : v[b] = (n:ℝ) * 2^(L-23) := by
    rw [pos_word (by omega : b < 255*2^23),num_value]
    simp only [Bool.false_eq_true,↓reduceIte,one_mul,Nat.cast_one,div_one]
    rw [show L-23 = (max (b/2^23) 1 : Nat) - (150:ℤ) by unfold L; omega]
  have henc : ((L+127-1)*2^23 + ((n+1:Nat):ℤ)).toNat = b+1 := by
    unfold L n; split <;> omega
  have hv' := upper_neighbor hl hn hlo henc hb
  rw [hv,hv']
  constructor
  · exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  rcases hl.eq_or_lt with h|h
  · rw [← h]; norm_num; linarith [Nat.cast_nonneg (α := ℝ) n]
  · have hn' : (2:ℝ)^23 ≤ n := by exact_mod_cast hlo h
    linarith [mul_le_mul_of_nonneg_right hn' (by positivity : (0:ℝ) ≤ 2^(L-23))]

private theorem step_one (ha : a < 255*2^23) (hb : b < 255*2^23)
    (hle : a ≤ b+1) (hge : b ≤ a+1) :
    |v[b] - v[a]| ≤ v[a] / 2^23 + 1 / 2^149 := by
  rcases lt_trichotomy a b with h|rfl|h
  · rw [show b = a+1 by omega] at hb ⊢
    obtain ⟨hl,hu⟩ := adjacent hb
    rwa [abs_of_nonneg (sub_nonneg.mpr hl)]
  · rw [sub_self,abs_zero]
    have := (pos_value ha).1
    positivity
  · rw [show a = b+1 by omega] at ha ⊢
    obtain ⟨hl,hu⟩ := adjacent ha
    rw [abs_of_nonpos (sub_nonpos.mpr hl)]
    linarith

private theorem step_two (ha : a < 255*2^23) (hb : b < 255*2^23)
    (hk : k ≤ 2) (hle : a ≤ b+k) (hge : b ≤ a+k) :
    |v[b] - v[a]| ≤ (k:ℝ) * (2.01/2^24) * v[a] + 1 / 2^147 := by
  have hp := (pos_value ha).1
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl
  · rw [show a = b by omega,sub_self,abs_zero,Nat.cast_zero,zero_mul,zero_mul,zero_add]
    positivity
  · rw [Nat.cast_one]
    linarith [step_one ha hb hle hge]
  let d := (a+b)/2
  have hd : d < 255*2^23 := by unfold d; omega
  have h₁ := step_one ha hd (by unfold d; omega) (by unfold d; omega)
  have h₂ := step_one hd hb (by unfold d; omega) (by unfold d; omega)
  rw [Nat.cast_ofNat]
  exact (abs_sub_le _ v[d] _).trans (by linarith [(abs_le.mp h₁).2])

private theorem upper_mag (hf : (f32.ex false c).fin = true) (hz : |v[c]| ≤ 2^41) :
    c % 2^31 < 254*2^23 := by
  have ht := f32_magnitude hf
  by_contra! h
  obtain ⟨s,-,-,he⟩ := f32_raw rfl ht
  rw [he,num_abs,show c%2^31/2^23 = 254 by omega] at hz
  norm_num at hz
  linarith [show 0 ≤ ((c%2^31%2^23 : Nat) : ℝ) by positivity]

private theorem near_zero (h : r%2^31 ≤ 2) :
    |v[r]| ≤ 2 / 2^149 := by
  obtain ⟨s,-,-,he⟩ := f32_raw rfl (by omega : r%2^31 < 255*2^23)
  rw [he,num_abs,show r%2^31/2^23 = 0 by omega,Nat.mod_eq_of_lt (by omega : r%2^31 < 2^23)]
  have hm : ((r%2^31 : Nat):ℝ) ≤ 2 := by exact_mod_cast h
  norm_num
  rw [show (2:Nat)^31 = 2147483648 by rfl] at hm
  linarith

/-- The only two nonzero step budgets in the model are one and two.
The same inequality includes step budget zero for relative or absolute
error specifications. -/
theorem f32_step_error (hf : (f32.ex false c).fin = true) (hz : |v[c]| ≤ 2^41)
    (hk : k ≤ 2) (hd : |f32.ord r - f32.ord c| ≤ (k : ℤ)) :
    (f32.ex false r).fin = true ∧
    |v[r] - v[c]| ≤ (k:ℝ) * (2.01/2^24) * |v[c]| + 1 / 2^147 ∧
    (0 ≤ v[c] → 0 ≤ v[f32.flush true r]) := by
  let a := c%2^31
  let b := r%2^31
  have hu : a < 254*2^23 := upper_mag hf hz
  have ha : a < 255*2^23 := by omega
  have ⟨h₁,h₂⟩ := abs_le.mp hd
  have hr : a ≤ b+k ∧ b ≤ a+k := by
    dsimp only [a,b]
    simp only [Fmt.ord,show f32.signMaskNat = 2^31 from rfl] at h₁ h₂
    split_ifs at h₁ h₂ <;> omega
  have hb : b < 255*2^23 := by omega
  obtain ⟨_,sc,hc,vc⟩ := value_parts (r := c) (b := a) rfl ha
  obtain ⟨hf',sr,hr',vr⟩ := value_parts (r := r) (b := b) rfl hb
  have hpa := pos_value ha
  have hpb := pos_value hb
  have ha' : |v[c]| = v[a] := by
    rw [vc]
    cases sc <;> simp only [Bool.false_eq_true,↓reduceIte,abs_neg,abs_of_nonneg hpa.1]
  refine ⟨hf',?_,?_⟩
  · by_cases h : sc = sr
    · rw [ha',vc,vr,h]
      have he := step_two ha hb hk hr.1 hr.2
      cases sr
      · exact he
      · change |-v[b] - -v[a]| ≤ _
        rw [neg_sub_neg,abs_sub_comm]
        exact he
    · have hh : a ≤ 2 ∧ b ≤ 2 := by
        cases sc <;> cases sr <;> first | exact absurd rfl h | simp only [↓reduceIte,Bool.false_eq_true] at hc hr'; omega
      refine (abs_sub _ _).trans ?_
      have h₀ : 0 ≤ (k:ℝ) * (2.01 / 2^24) * |v[c]| := by positivity
      linarith only [h₀,near_zero (r := r) hh.2,near_zero (r := c) hh.1]
  · intro hp
    obtain ⟨he,h⟩ := f32_flush hf'
    rw [he]
    split at h
    · obtain ⟨⟨s,hs⟩,-⟩ := h
      simp [hs,Ex.toRat]
    next hlarge =>
      change ¬b < 2^23 at hlarge
      rw [h,vr]
      have hp' := hpa.2 (by omega)
      have hs : sc = false := by
        cases sc
        · rfl
        simp only [↓reduceIte] at vc
        linarith
      have ht : sr = false := by
        rw [hs] at hc
        cases sr <;> simp only [Bool.false_eq_true,↓reduceIte] at hr' hc <;> first | rfl | omega
      rw [ht]
      exact hpb.1


/-- A rounded real followed by a bounded number of steps and a flush.
No width restriction on the word between the steps and the flush. -/
theorem Rounds.step {z : ℝ} (hc : Rounds f32 z c) (hz : |z| ≤ 2^40)
    (hk : k ≤ 2) (hd : |f32.ord r - f32.ord c| ≤ (k : ℤ)) :
    (f32.ex false (f32.flush true r)).fin = true ∧
    |v[f32.flush true r] - z| ≤ (1 + (k:ℝ)*2.011)/2^24 * |z| + 1/2^125 ∧
    (0 ≤ z → 0 ≤ v[f32.flush true r]) := by
  obtain ⟨hf,he,hp⟩ := hc.nearest hz
  have hu : |v[c]| ≤ |z| + (|z| / 2^24 + 1/2^150) := by
    linarith [abs_sub_abs_le_abs_sub v[c] z]
  obtain ⟨hf',he',hp'⟩ := f32_step_error hf (by linarith) hk hd
  obtain ⟨hf'',he''⟩ := f32_flush_error hf'
  refine ⟨hf'',?_,hp' ∘ hp⟩
  have hr := mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ (k:ℝ)*(2.01/2^24))
  have h₁ : (k : ℝ) ≤ 2 := by exact_mod_cast hk
  have h₂ := mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (abs_nonneg z)
  refine (abs_sub_le _ v[r] _).trans ?_
  linarith only [hr,h₁,h₂,he,he',he'',abs_sub_le v[r] v[c] z]

#print axioms Rounds.step

end Lachesis.Float
