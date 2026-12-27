import Kernels.SparseAttention.Peak
import Kernels.SparseAttention.Selection
import Kernels.SparseAttention.Score

/-! # The physical computation is a computation on the selected positions

The count affects the mask, not the physical loads. A masked key can
therefore have a nonzero rotary score, and an older main part. It is
the finiteness of the peer score that makes the sum minus infinity.
The resulting zero probability annihilates the actual value, even
in a dot instruction with some *other* nonfinite operand. -/

namespace Lachesis.SparseAttention
open Front
open Lachesis.Float (f32 MaxInput)

variable {k : KLaunch} {d : KDecoded} {r g t b h i : Nat} {w : Row}

theorem Score.width {q v m y} (a : Score q v m b y) : y < 2^32 := by
  obtain ⟨_,_,_,_,a⟩ := a
  exact a.width

theorem Half.zero {y : Nat} (h : Half 0 y) : y = 0 := by
  change (y == 0) = true at h
  exact eq_of_beq h

namespace Ordinary
variable (a : Ordinary k d r g) (c : Computes k d r g false w)
include a c

theorem masked (ht : t < tiles k r) (hb : b < 2) (hh : h < 32) (hi : i < 32)
    (hs : selected k r (64*t+(32*b+i)) = false) : (w.lane t b h).score i = negInf := by
  have u := (c.1 t ht b hb h hh).1 i hi
  dsimp only at u
  rw [hs] at u
  exact u.masked hb (a.2.2.2.1 h hh) (fun _ => a.physical ht (by omega))

theorem peak (ht : t < tiles k r) (hb : b < 2) (hh : h < 32) :
    MaxInput (w.lane t b h).peak := by
  have u := c.1 t ht b hb h hh
  refine u.2.1.input (fun i hi => ?_) a.1 a.2.2.1
  have v := u.1 i hi
  dsimp only at v
  cases e : selected k r (64*t+(32*b+i)) with
  | false =>
    have he := a.masked c ht hb hh hi e
    refine ⟨⟨v.width,.inr he⟩,?_⟩
    rw [he]
    change |((0 : ℚ) : ℝ)| ≤ _
    norm_num
  | true =>
    rw [e] at v
    have hv := v.error hb (a.2.2.2.1 h hh) (fun _ => a.physical ht (by omega))
      (s := 0) le_rfl (by norm_num) le_rfl
    exact ⟨⟨v.width,.inl hv.1⟩,hv.2.1⟩

theorem center (ht : t < tiles k r) (hb : b < 2) (hh : h < 32) :
    (w.lane t b h).center < 2^32 ∧ (f32.ex false (w.lane t b h).center).fin = true := by
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    have ho : let y := if t = 0 then 0xf149f2ca else (w.lane (t-1) b h).center
              y < 2^32 ∧ (f32.ex false y).fin = true := by
      dsimp only
      split
      · exact ⟨by decide,rfl⟩
      · exact ih _ (by omega) (by omega)
    have u := c.1 _ ht b hb h hh
    have m := (u.2.2.1.maximum (a.peak c ht hb hh) (a.peak c ht (by omega) hh)).1
    have hc := u.2.2.2.2.2.1
    split at hc
    · have mh := hc.1.maximum m ⟨ho.1,.inl ho.2⟩
      exact ⟨mh.1.1,(mh.2.2.2 ho.2).1⟩
    · rw [hc.1]; exact ho

theorem probability (ht : t < tiles k r) (hb : b < 2) (hh : h < 32) (hi : i < 32)
    (hs : selected k r (64*t+(32*b+i)) = false) : (w.lane t b h).rounded i = 0 := by
  obtain ⟨z,hz,hp⟩ := (c.1 t ht b hb h hh).2.2.2.2.2.2.1
  obtain ⟨x,hx,he,hr⟩ := hp i hi
  rw [a.masked c ht hb hh hi hs] at hx
  have hc := a.center c ht hb hh
  obtain rfl := Float.f32_fma_masked hx a.1 (hz.negate hc.1 hc.2).1
  have e : (w.lane t b h).power i = 0 := he.2
  rw [e] at hr
  exact hr.zero

theorem logical (hp : pool k < 2^31) : Computes k d r g true w := by
  refine ⟨fun t ht b hb h hh => ⟨fun i hi => ?_, (c.1 t ht b hb h hh).2⟩,
    fun t ht h hh e he => ?_, c.2.2⟩
  · have u := (c.1 t ht b hb h hh).1 i hi
    dsimp only at u ⊢
    cases hs : selected k r (64*t+(32*b+i)) with
    | true =>
      rw [hs, funext (operand_selected d hp (by omega) hs)] at u
      exact u
    | false =>
      rw [a.masked c ht hb hh hi hs]
      have zero : operand k d true r t (32*b+i) = fun _ => 0 := by funext e; simp [operand,hs]
      rw [zero]
      exact Score.zero ..
  · obtain ⟨x,hx,v⟩ := c.2.1 t ht h hh e he
    refine ⟨x,hx,v.mask fun j hj => ?_⟩
    cases hs : selected k r (64*t+j) with
    | true => exact .inl (operand_selected d hp hj hs e)
    | false =>
      exact .inr ⟨a.probability c ht (by omega) hh (by omega)
        (by rwa [show 32*(j/32)+j%32 = j by omega]), (a.physical ht hj (by omega : e < 576)).1⟩

end Ordinary
end Lachesis.SparseAttention
