import Kernels.SparseAttention.Spec
import Proofs.Kit.Value.Select
import Proofs.Kit.Value.Round.Compare

/-! # What the maximum and the centre retain

The maximum selects a word. Its two 16-way reductions can therefore
retain an index as well as bounding all the scores. The centre stays
finite even when none of them survives the mask. -/

namespace Lachesis.SparseAttention
open Lachesis.Float (f32 MaxInput)

variable {x y w s : Nat}
local notation "v[" x "]" => value f32 x

theorem G.width {a xs} (h : G a xs w) : w < 2^32 := AluOp.gives_f32_lt h

theorem G.negate (h : G .neg [x] w) (hx : x < 2^32) (hf : (f32.ex false x).fin = true) :
    (f32.ex false w).fin = true ∧ v[w] = -v[x] := by
  obtain ⟨t,ht⟩ := Float.Fmt.decode_fin hf
  have eq := Float.f32_round_ex .rn hx hf
  have step : ∀ p, f32.round .rn false false ((f32.ex false x).withSign (!(f32.ex false x).isNeg)) = some p →
      w = p := fun _ hp => Float.f32_scalar h hp
  rw [Float.Fmt.ex, ht, Float.Fmt.round] at eq
  simp only [Float.Fmt.ex, ht, Float.Ex.withSign, Float.Ex.isNeg, Float.Fmt.round] at step
  generalize (f32.model x).signBit = s at eq step
  simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, show f32.low = 0 from rfl,
    pow_zero, mul_one, Option.map_id'] at eq step
  have mag : f32.mag .rn (!s) false t.sig.natAbs 1 (t.exp - t.frac) =
      f32.mag .rn s false t.sig.natAbs 1 (t.exp - t.frac) := rfl
  rw [mag] at step
  generalize (if t.sig.natAbs = 0 then 0 else f32.mag .rn s false t.sig.natAbs 1 (t.exp - t.frac)) = b at eq step
  split at eq
  next hb =>
    rw [ite_eq_left hb] at step
    have hw := step _ rfl
    change b ≤ 2139095039 at hb
    let L : ℤ := (max (b/2^23) 1 : Nat) - (127:ℤ)
    let r := b % 2^23 + if b < 2^23 then 0 else 2^23
    have hl : -126 ≤ L := by unfold L; omega
    have hu : L ≤ 127 := by unfold L; omega
    have hr : r < 2^24 := by unfold r; split <;> omega
    have hn : -126 < L → 2^23 ≤ r := by unfold r L; split <;> omega
    have he : b = ((L+126)*2^23 + r).toNat := by unfold L r; split <;> omega
    unfold value
    rw [hw, ← Option.some.inj eq, he, (Float.f32_signed_place s hl hu hr hn).2,
      (Float.f32_signed_place (!s) hl hu hr hn).2]
    exact ⟨(Float.f32_signed_place (!s) hl hu hr hn).1, by cases s <;> simp⟩
  next =>
    cases s <;> first
      | change some 0xff800000 = some x at eq; cases eq; contradiction
      | change some 0x7f800000 = some x at eq; cases eq; contradiction

theorem G.maximum (h : G high [x,y] w) (hx : MaxInput x) (hy : MaxInput y) :
    MaxInput w ∧ (w = x ∨ w = y) ∧
    (f32.ex false x).Below (f32.ex false w) ∧ (f32.ex false y).Below (f32.ex false w) := by
  obtain ⟨hw,hm,hb⟩ := hx.single.two hy.single w
    ⟨[x,y], .cons rfl (.cons rfl .nil), h⟩
  exact ⟨hw,hm,hb _ (.inl rfl),hb _ (.inr rfl)⟩

theorem Fold.maximum {a : Nat → Nat} (h : Fold high negInf a w)
    (ha : ∀ i < 16, MaxInput (a i)) :
    MaxInput w ∧ (w = negInf ∨ ∃ i < 16, w = a i) ∧
      ∀ i < 16, (f32.ex false (a i)).Below (f32.ex false w) := by
  obtain ⟨z,hz,rfl,h⟩ := h
  suffices ∀ n ≤ 16, MaxInput (z n) ∧ (z n = negInf ∨ ∃ i < n, z n = a i) ∧
      ∀ i < n, (f32.ex false (a i)).Below (f32.ex false (z n)) from this 16 le_rfl
  intro n
  induction n with
  | zero => rw [hz]; exact fun _ => ⟨⟨by decide, .inr rfl⟩, .inl rfl, fun i hi => by omega⟩
  | succ n ih =>
    intro hn
    obtain ⟨hx,hs,hb⟩ := ih (by omega)
    obtain ⟨hw,e,hl,hr⟩ := (h n hn).maximum hx (ha n hn)
    refine ⟨hw,?_,fun i hi => ?_⟩
    · rcases e with e|e
      · rw [e]; exact hs.imp_right fun ⟨i,hi,ei⟩ => ⟨i,by omega,ei⟩
      · exact .inr ⟨n,by omega,e⟩
    · by_cases e : i = n
      · exact e ▸ hr
      · exact (hb i (by omega)).trans hl

theorem Peak.maximum {a : Nat → Nat} (h : Peak a s w) (ha : ∀ i < 32, MaxInput (a i)) :
    ∃ m, G .mul [m,s] w ∧ MaxInput m ∧ (m = negInf ∨ ∃ i < 32, m = a i) ∧
      ∀ i < 32, (f32.ex false (a i)).Below (f32.ex false m) := by
  obtain ⟨x,y,m,hx,hy,hm,hw⟩ := h
  obtain ⟨fx,sx,bx⟩ := hx.maximum fun i hi => ha i (by omega)
  obtain ⟨fy,sy,by'⟩ := hy.maximum fun i hi => ha (16+i) (by omega)
  obtain ⟨fm,sm,bl,br⟩ := hm.maximum fx fy
  refine ⟨m,hw,fm,?_,fun i hi => ?_⟩
  · rcases sm with rfl|rfl
    · exact sx.imp_right fun ⟨i,hi,e⟩ => ⟨i,by omega,e⟩
    · exact sy.imp_right fun ⟨i,hi,e⟩ => ⟨16+i,by omega,e⟩
  · by_cases e : i < 16
    · exact (bx i e).trans bl
    · rw [show i = 16+(i-16) by omega]
      exact (by' _ (by omega)).trans br

theorem G.masked_mul (h : G .mul [negInf,s] w) (hs : (f32.ex false s).pos = true) :
    w = negInf := by
  apply Float.f32_scalar h
  simp only [List.map_cons, List.map_nil, show f32.ex false negInf = .inf true from rfl]
  cases he : f32.ex false s <;> rw [he] at hs <;> try contradiction
  case num b n d e =>
    cases b <;> cases n <;> first | contradiction | rfl

theorem Peak.input {a : Nat → Nat} (h : Peak a s w)
    (ha : ∀ i < 32, MaxInput (a i) ∧ |v[a i]| ≤ 2^42)
    (hs : (f32.ex false s).pos = true) (hu : v[s] ≤ 1) : MaxInput w := by
  obtain ⟨m,hw,fm,sm,-⟩ := h.maximum fun i hi => (ha i hi).1
  refine ⟨hw.width,?_⟩
  rcases fm.2 with hf|e
  · obtain ⟨fs,sp⟩ := Float.f32_pos hs
    have hb : |v[m]| ≤ 2^42 := by
      rcases sm with rfl|⟨i,hi,rfl⟩
      · contradiction
      exact (ha i hi).2
    have hm : |v[m] * v[s]| ≤ 2^120 := by
      rw [abs_mul, abs_of_pos (show 0 < v[s] from sp)]
      exact (mul_le_of_le_one_right (abs_nonneg _) hu).trans (hb.trans (by norm_num))
    exact .inl (Float.f32_mul hw hf fs hm).1
  · subst m
    exact .inr (hw.masked_mul hs)

theorem Peak.empty {a : Nat → Nat} (h : Peak a s w)
    (ha : ∀ i < 32, a i = negInf) (hs : (f32.ex false s).pos = true) : w = negInf := by
  obtain ⟨m,hw,-,sm,-⟩ := h.maximum fun i hi => by rw [ha i hi]; exact ⟨by decide, .inr rfl⟩
  have e : m = negInf := sm.elim id fun ⟨i,hi,ei⟩ => ei.trans (ha i hi)
  subst m
  exact hw.masked_mul hs

end Lachesis.SparseAttention
