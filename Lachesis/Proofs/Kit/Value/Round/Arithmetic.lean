import Proofs.Kit.Value.Round.Nearest
import Proofs.Kit.Value.Select
import Proofs.Kit.Step

/-!
# From a scalar arithmetic step to a real error

The exact operands supplied by the decoder are dyadics. The
denominator-one property is preserved by the basic arithmetic, so
the only rounding error is in the destination. In particular we do
not round the product in a fused multiply-add.
-/

namespace Lachesis.Float

open FloatLib.Floats.Formats.BinaryInterchange

private def Dyadic (e : Ex) (u : ℝ) : Prop :=
  (∃ s n q, e = .num s n 1 q) ∧ (e.toRat : ℝ) = u

private theorem decoded {f : Fmt} {x : Nat} (hx : (f.ex false x).fin = true) :
    Dyadic (f.ex false x) ((f.ex false x).toRat : ℝ) := by
  obtain ⟨t,ht⟩ := Fmt.decode_fin hx
  rw [Fmt.ex,ht]
  exact ⟨⟨_,_,_,rfl⟩,rfl⟩

variable {a b : Ex} {u v : ℝ}

private theorem Dyadic.neg (ha : Dyadic a u) : Dyadic (a.withSign !a.isNeg) (-u) := by
  obtain ⟨⟨s,n,q,rfl⟩,rfl⟩ := ha
  refine ⟨⟨_,_,_,rfl⟩,?_⟩
  cases s <;> simp [Ex.withSign,Ex.isNeg,num_value]

private theorem Dyadic.mul (ha : Dyadic a u) (hb : Dyadic b v) : Dyadic (a.mul b) (u*v) := by
  obtain ⟨⟨s,n,q,rfl⟩,rfl⟩ := ha
  obtain ⟨⟨t,r,p,rfl⟩,rfl⟩ := hb
  refine ⟨⟨_,_,_,rfl⟩,?_⟩
  cases s <;> cases t <;> simp [Ex.mul,num_value,zpow_add₀ (two_ne_zero : (2:ℝ) ≠ 0)] <;> ring

private theorem Dyadic.add (m : Mode) (ha : Dyadic a u) (hb : Dyadic b v) :
    Dyadic (a.add m b) (u+v) := by
  obtain ⟨⟨s,n,q,rfl⟩,rfl⟩ := ha
  obtain ⟨⟨t,r,p,rfl⟩,rfl⟩ := hb
  refine ⟨⟨_,_,_,rfl⟩,?_⟩
  rw [over_rat s n (min_le_left q p),over_rat t r (min_le_right q p), ← add_mul, ← Int.cast_add]
  simp only [Ex.add,one_mul,num_value, Nat.cast_one,div_one]
  generalize Ex.over s n 1 (q-min q p) + Ex.over t r 1 (p-min q p) = z
  rw [← mul_assoc]
  congr 1
  by_cases hz : z = 0
  · simp [hz]
  simp only [hz,↓reduceIte,decide_eq_true_eq]
  split
  · rw [neg_one_mul,← Int.cast_natCast,← Int.cast_neg]
    congr 1; omega
  · rw [one_mul,← Int.cast_natCast]
    congr 1; omega

variable {x y z w : Nat} {o : Arith} {m : Mode} {xs : List Nat}

theorem f32_scalar (hg : (AluOp.flt o f32 1 m false false).gives xs w) {p : Nat}
    (hp : f32.round m false false (o.eval m (xs.map (f32.ex false))) = some p) :
    w = p := (AluOp.gives_flt_some (o := o) (m := m) (sat := false) hp).mp hg

private theorem Dyadic.step (hg : (AluOp.flt o f32 1 .rn false false).gives xs w)
    (h : Dyadic (o.eval .rn (xs.map (f32.ex false))) u) (hb : |u| ≤ 2^120) :
    (f32.ex false w).fin = true ∧
      |((f32.ex false w).toRat : ℝ) - u| ≤ max (|u| / 2^24) (1 / 2^150) ∧
      (0 ≤ u → 0 ≤ ((f32.ex false w).toRat : ℝ)) := by
  obtain ⟨⟨s,n,q,he⟩,rfl⟩ := h
  rw [he] at hb ⊢
  obtain ⟨p,hp,h⟩ := f32_nearest s (by decide : 0 < 1) (hb.trans (by norm_num))
  rw [f32_scalar hg (by rw [he]; exact hp : f32.round .rn false false _ = some p)]
  exact h


theorem f32_add (hg : (AluOp.flt .add f32 1 .rn false false).gives [x,y] w)
    (hx : (f32.ex false x).fin = true) (hy : (f32.ex false y).fin = true)
    (hb : |((f32.ex false x).toRat : ℝ) + ((f32.ex false y).toRat : ℝ)| ≤ 2^120) :
    let z := ((f32.ex false x).toRat : ℝ) + ((f32.ex false y).toRat : ℝ)
    (f32.ex false w).fin = true ∧
      |((f32.ex false w).toRat : ℝ) - z| ≤ max (|z| / 2^24) (1 / 2^150) ∧
      (0 ≤ z → 0 ≤ ((f32.ex false w).toRat : ℝ)) :=
  Dyadic.step hg ((decoded hx).add _ (decoded hy)) hb

private theorem exact_sub (m : Mode)
    (hx : (f32.ex false x).fin = true) (hy : (f32.ex false y).fin = true) :
    Dyadic (Arith.sub.eval m ([x,y].map (f32.ex false)))
      (((f32.ex false x).toRat : ℝ) - ((f32.ex false y).toRat : ℝ)) := by
  rw [sub_eq_add_neg]
  exact (decoded hx).add _ (decoded hy).neg

theorem f32_sub (hg : (AluOp.flt .sub f32 1 .rn false false).gives [x,y] w)
    (hx : (f32.ex false x).fin = true) (hy : (f32.ex false y).fin = true)
    (hb : |((f32.ex false x).toRat : ℝ) - ((f32.ex false y).toRat : ℝ)| ≤ 2^120) :
    let z := ((f32.ex false x).toRat : ℝ) - ((f32.ex false y).toRat : ℝ)
    (f32.ex false w).fin = true ∧
      |((f32.ex false w).toRat : ℝ) - z| ≤ max (|z| / 2^24) (1 / 2^150) := by
  obtain ⟨hf,he,-⟩ := Dyadic.step hg (exact_sub _ hx hy) hb
  exact ⟨hf,he⟩

theorem f32_mul (hg : (AluOp.flt .mul f32 1 .rn false false).gives [x,y] w)
    (hx : (f32.ex false x).fin = true) (hy : (f32.ex false y).fin = true)
    (hb : |((f32.ex false x).toRat : ℝ) * ((f32.ex false y).toRat : ℝ)| ≤ 2^120) :
    let z := ((f32.ex false x).toRat : ℝ) * ((f32.ex false y).toRat : ℝ)
    (f32.ex false w).fin = true ∧
      |((f32.ex false w).toRat : ℝ) - z| ≤ max (|z| / 2^24) (1 / 2^150) ∧
      (0 ≤ z → 0 ≤ ((f32.ex false w).toRat : ℝ)) :=
  Dyadic.step hg ((decoded hx).mul (decoded hy)) hb

theorem f32_fma (hg : (AluOp.flt .fma f32 1 .rn false false).gives [x,y,z] w)
    (hx : (f32.ex false x).fin = true) (hy : (f32.ex false y).fin = true)
    (hz : (f32.ex false z).fin = true)
    (hb : |((f32.ex false x).toRat : ℝ) * ((f32.ex false y).toRat : ℝ) +
      ((f32.ex false z).toRat : ℝ)| ≤ 2^120) :
    let a := ((f32.ex false x).toRat : ℝ) * ((f32.ex false y).toRat : ℝ) +
      ((f32.ex false z).toRat : ℝ)
    (f32.ex false w).fin = true ∧
      |((f32.ex false w).toRat : ℝ) - a| ≤ max (|a| / 2^24) (1 / 2^150) := by
  obtain ⟨hf,he,-⟩ := Dyadic.step hg (((decoded hx).mul (decoded hy)).add _ (decoded hz)) hb
  exact ⟨hf,he⟩


/-- The integer grid used for extracting an exponent. On this
positive binade the low bit has value 1. -/
theorem f32_add_rm_floor (hg : (AluOp.flt .add f32 1 .rm false false).gives [x,y] w)
    (hx : (f32.ex false x).fin = true) (hy : (f32.ex false y).fin = true)
    (hl : 2^23 ≤ ((f32.ex false x).toRat : ℝ) + ((f32.ex false y).toRat : ℝ))
    (hu : ((f32.ex false x).toRat : ℝ) + ((f32.ex false y).toRat : ℝ) < 2^24) :
    let a := ((f32.ex false x).toRat : ℝ) + ((f32.ex false y).toRat : ℝ)
    w = 149 * 2^23 + ⌊a⌋₊ ∧ (f32.ex false w).fin = true ∧
      ((f32.ex false w).toRat : ℝ) = ⌊a⌋₊ := by
  obtain ⟨⟨s,n,q,he⟩,h⟩ := (decoded hx).add .rm (decoded hy)
  rw [he,num_value] at h
  dsimp only
  generalize ((f32.ex false x).toRat : ℝ) + ((f32.ex false y).toRat : ℝ) = a at h hl hu ⊢
  have ha : 0 < a := by linarith
  have hs : s = false := by
    cases s
    · rfl
    simp only [↓reduceIte,neg_one_mul,Nat.cast_one,div_one] at h
    linarith [show (0:ℝ) ≤ n*2^q by positivity]
  subst s
  simp only [Bool.false_eq_true,↓reduceIte,one_mul] at h
  have hn : 0 < n := by
    by_contra! hn
    have : n = 0 := by omega
    simp [this] at h
    linarith
  obtain ⟨L,-,hi,lo,_,-,-,hm⟩ := f32.grid false hn (by decide : 0 < 1) q
  rw [h] at hi lo hm
  have heq : L = 23 := by
    have h₁ := (zpow_lt_zpow_iff_right₀ (by norm_num : (1:ℝ) < 2)).mp
      (lt_of_le_of_lt (show (2:ℝ)^(23:ℤ) ≤ a by simpa using hl) hi)
    have h₂ := (zpow_lt_zpow_iff_right₀ (by norm_num : (1:ℝ) < 2)).mp
      (lt_of_le_of_lt (lo (by change (1:ℤ)-127 < L; omega))
        (show a < (2:ℝ)^(24:ℤ) by simpa using hu))
    omega
  subst L
  have hrl : 2^23 ≤ ⌊a⌋₊ := Nat.le_floor (by exact_mod_cast hl)
  have hru : ⌊a⌋₊ < 2^24 := (Nat.floor_lt ha.le).mpr (by exact_mod_cast hu)
  have hm' : f32.mag .rm false false n 1 q = 149 * 2^23 + ⌊a⌋₊ := by
    change _ = ((23+127-1:ℤ)*2^23+(⌊a * 2^((23:ℤ)-23)⌋₊:ℤ)).toNat at hm
    rw [hm,sub_self,zpow_zero,mul_one]
    omega
  have hw : w = 149 * 2^23 + ⌊a⌋₊ := by
    apply f32_scalar hg
    change f32.round .rm false false ((f32.ex false x).add .rm (f32.ex false y)) = _
    rw [he,Fmt.round,ite_eq_right hn.ne',hm',ite_eq_left (by change _ ≤ 2139095039; omega)]
    simp [Fmt.sign,show f32.low = 0 from rfl]
  obtain ⟨hf,hv⟩ := f32_signed_place false (L := 23) (by decide) (by decide) hru (fun _ => hrl)
  have hb : f32.sign false + ((23+126:ℤ)*2^23 + ⌊a⌋₊).toNat = w := by
    rw [show f32.sign false = 0 from rfl]
    omega
  rw [hb] at hf hv
  exact ⟨hw,hf,by simpa using hv⟩

/-- Exactness of a representable difference. The target significand
need not be normalized. This covers small integers and subtraction
of a word from zero. -/
theorem f32_sub_exact (hg : (AluOp.flt .sub f32 1 .rn false false).gives [x,y] w)
    (hx : (f32.ex false x).fin = true) (hy : (f32.ex false y).fin = true)
    {k : Nat} {l : ℤ} (hk : k < 2^24) (hl : -126 ≤ l)
    (he : |((f32.ex false x).toRat : ℝ) - ((f32.ex false y).toRat : ℝ)| = (k:ℝ) * 2^(l-23))
    (hb : (k:ℝ) * 2^(l-23) ≤ 2^127) :
    (f32.ex false w).fin = true ∧ ((f32.ex false w).toRat : ℝ) =
      ((f32.ex false x).toRat : ℝ) - ((f32.ex false y).toRat : ℝ) := by
  obtain ⟨⟨s,n,q,h⟩,hv⟩ := exact_sub .rn hx hy
  rw [← hv,h,num_abs] at he
  rw [← hv,h,num_value]
  obtain ⟨L,hL,hi,lo,r,hr,hm⟩ := f32.grid_rn s n (by decide : 0 < 1) q
  have hm₀ : (2:ℝ)^127 ≤ (2*2^f32.fracWidth-1) * 2^((f32.exponentBias:ℤ)-f32.fracWidth) := by
    change (2:ℝ)^127 ≤ (2*2^23-1) * 2^(104:ℤ)
    norm_num
  obtain ⟨hu,hn,ht⟩ := Fmt.rn_fits (.inr (.inr rfl)) (he.trans_le (hb.trans hm₀)) hL hi lo hr
  have hw := f32_scalar hg (p := f32.sign s + ((L+f32.exponentBias-1)*2^f32.fracWidth+r).toNat)
    (by rw [h,Fmt.round,hm,ite_eq_left ht] <;> simp [show f32.low = 0 from rfl])
  obtain ⟨hf,hres⟩ := Fmt.ex_place (.inr (.inr rfl)) s hL hu hn ht
  rw [hw,hres]
  refine ⟨hf,?_⟩
  have hl' : L ≤ l := by
    by_contra! hh
    have ht := lo (by change (1:ℤ)-127 < L; omega)
    rw [he] at ht
    have hk' : (k:ℝ) < (2:ℝ)^(24:ℤ) := by exact_mod_cast hk
    have hq := ht.trans_lt (mul_lt_mul_of_pos_right hk' (by positivity : (0:ℝ) < 2^(l-23)))
    rw [← zpow_add₀ two_ne_zero] at hq
    have := (zpow_lt_zpow_iff_right₀ (by norm_num : (1:ℝ) < 2)).mp hq
    omega
  rw [he,show f32.fracWidth = 23 from rfl,Nat.cast_ofNat,mul_assoc (k:ℝ),← zpow_add₀ two_ne_zero,
    show l-23+(23-L) = (↑(l-L).toNat : ℤ) by omega,zpow_natCast] at hr
  have heq : (r:ℝ) = k * 2^(l-L) := by
    let a := k * 2^(l-L).toNat
    have ha : (a:ℝ) = k * 2^(l-L) := by
      rw [show l-L = (↑(l-L).toNat : ℤ) by omega,zpow_natCast]
      simp only [a,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
    have hr' : |(r:ℝ) - a| ≤ 1/2 := by simpa only [a,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using hr
    obtain ⟨ha₁,ha₂⟩ := abs_le.mp hr'
    suffices r = a by rw [this,ha]
    rcases lt_trichotomy r a with h|h|h
    · have : (r:ℝ)+1 ≤ a := by exact_mod_cast Nat.succ_le_of_lt h
      linarith
    · exact h
    · have : (a:ℝ)+1 ≤ r := by exact_mod_cast Nat.succ_le_of_lt h
      linarith
  rw [mul_assoc,he,heq,mul_assoc (k:ℝ),← zpow_add₀ two_ne_zero,sub_add_sub_cancel]
  rfl

theorem f32_sub_int_exact {n : ℤ}
    (hg : (AluOp.flt .sub f32 1 .rn false false).gives [x,y] w)
    (hx : (f32.ex false x).fin = true) (hy : (f32.ex false y).fin = true)
    (he : ((f32.ex false x).toRat : ℝ) - ((f32.ex false y).toRat : ℝ) = n)
    (hn : |n| ≤ 2^23) : (f32.ex false w).fin = true ∧ ((f32.ex false w).toRat : ℝ) = n := by
  rw [← he]
  rw [abs_le] at hn
  apply f32_sub_exact (k := n.natAbs) (l := 23) hg hx hy (by omega) (by decide)
  · rw [he,sub_self,zpow_zero,mul_one,← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]
  · rw [sub_self,zpow_zero,mul_one]
    exact_mod_cast (show n.natAbs ≤ 2^127 by omega)

#print axioms f32_fma
#print axioms f32_add_rm_floor
#print axioms f32_sub_int_exact

end Lachesis.Float
