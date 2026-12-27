import Kernels.SparseAttention.Spec
import Proofs.Kit.Value.Dot

/-!
# Zero products in QK and PV

The zero product may carry a different raw exponent. Both folds of
`Numerics.fused` ignore it. Keep the actual accumulator at every step,
even where another input to the step is nonfinite and D37 applies.
-/

namespace Lachesis.SparseAttention
open Numerics
open Lachesis.Float (Term bf16 f32)
set_option maxRecDepth 2048

private theorem same_fold {ps qs : List Term}
    (h : List.Forall₂ (fun u v => u = v ∨ u.sig = 0 ∧ v.sig = 0) ps qs)
    (f : ℤ → Term → ℤ) (hz : ∀ z t, t.sig = 0 → f z t = z) (z : ℤ) :
    ps.foldl f z = qs.foldl f z := by
  induction h generalizing z with
  | nil => rfl
  | cons ht _ ih =>
    rw [List.foldl_cons, List.foldl_cons, ih]
    rcases ht with rfl | ⟨h₁, h₂⟩
    · rfl
    · rw [hz z _ h₁, hz z _ h₂]

private theorem same_fused {ps qs : List Term}
    (h : List.Forall₂ (fun u v => u = v ∨ u.sig = 0 ∧ v.sig = 0) ps qs)
    (t : Term) : fused 25 (-133) (t :: ps) = fused 25 (-133) (t :: qs) := by
  have ht : List.Forall₂ (fun u v => u = v ∨ u.sig = 0 ∧ v.sig = 0) (t :: ps) (t :: qs) :=
    .cons (.inl rfl) h
  simp only [fused, same_fold ht (fun e u => if u.sig == 0 then e else max e u.exp)
    (by intro e u hu; simp [hu])]
  refine Prod.ext ?_ rfl
  exact same_fold ht _ (by intro z u hu; simp [hu]) 0

/-- Work backwards from the logical product. Whenever it is specified,
the physical product is specified too. -/
private theorem same_terms {a b a' b' : Nat → Nat} {is : List Nat} {qs : List Term}
    (h : ∀ i ∈ is, ∀ x y, bf16.decode (a' i) = some x → bf16.decode (b' i) = some y →
      ∃ u v, bf16.decode (a i) = some u ∧ bf16.decode (b i) = some v ∧
        (u.mul v = x.mul y ∨ (u.mul v).sig = 0 ∧ (x.mul y).sig = 0))
    (hq : ((is.map fun i => (a' i, b' i)).mapM fun (u, v) =>
      do pure ((← bf16.decode u).mul (← bf16.decode v))) = some qs) :
    ∃ ps, ((is.map fun i => (a i, b i)).mapM fun (u, v) =>
      do pure ((← bf16.decode u).mul (← bf16.decode v))) = some ps ∧
      ps.length = is.length ∧ qs.length = is.length ∧
      List.Forall₂ (fun u v => u = v ∨ u.sig = 0 ∧ v.sig = 0) ps qs := by
  induction is generalizing qs with
  | nil => cases hq; exact ⟨[], rfl, rfl, rfl, .nil⟩
  | cons i is ih =>
    simp only [List.map_cons, List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at hq
    obtain ⟨_, ⟨x, hx, y, hy, rfl⟩, qs, hq, rfl⟩ := hq
    obtain ⟨ps, hp, hl, hl', hr⟩ := ih (fun j hj => h j (.tail _ hj)) hq
    obtain ⟨u, v, hu, hv, hxy⟩ := h i (.head _) x y hx hy
    refine ⟨u.mul v :: ps, ?_, by simp [hl], by simp [hl'], .cons hxy hr⟩
    rw [List.map_cons, List.mapM_cons, hp]
    simp only [hu, hv, Option.bind_eq_bind, Option.bind_some, Option.pure_def]

private theorem same_dot {a b a' b' : Nat → Nat} {c w : Nat}
    (h : ∀ i < 16, ∀ x y, bf16.decode (a' i) = some x → bf16.decode (b' i) = some y →
      ∃ u v, bf16.decode (a i) = some u ∧ bf16.decode (b i) = some v ∧
        (u.mul v = x.mul y ∨ (u.mul v).sig = 0 ∧ (x.mul y).sig = 0))
    (hw : dot core blackwell [] [] ⟨(List.range 16).map a', operand_length⟩
      ⟨(List.range 16).map b', operand_length⟩ c = some w) :
    dot core blackwell [] [] ⟨(List.range 16).map a, operand_length⟩
      ⟨(List.range 16).map b, operand_length⟩ c = some w := by
  obtain ⟨qs, hq, -⟩ := Option.bind_eq_some_iff.mp hw
  simp only [core, Elt.decode, List.zip_map'] at hq
  obtain ⟨ps, hp, hl, hl', hr⟩ := same_terms (is := List.range 16)
    (fun i hi => h i (List.mem_range.mp hi)) hq
  have he : addChunk f32 false 25 (-133) c ps = addChunk f32 false 25 (-133) c qs := by
    cases ht : f32.decode c with
    | none => simp [addChunk, Elt.decode, ht]
    | some t => simp [addChunk, Elt.decode, ht, same_fused hr t]
  simp only [dot, core, List.zip_map', Elt.decode] at hw ⊢
  rw [hp]
  rw [hq] at hw
  simpa only [blackwell, Elt.bits,
    show bf16.bits = 16 from rfl, Key.terms, Option.bind_eq_bind, Option.bind_some, Option.getD_none,
    show (8 * 32 / 16 : Nat) = 16 from rfl,
    one_chunk (show (ps.map (·, false)).length = 16 by simpa using hl),
    one_chunk (show (qs.map (·, false)).length = 16 by simpa using hl'),
    plain_anchors, List.map_nil, List.foldl_nil, List.map_map, Function.comp_def, List.map_id',
    List.foldlM_cons, List.foldlM_nil, show Elt.fl f32 ≠ Elt.fl Float.f16 by decide,
    ↓reduceIte, Option.pure_def, he] using hw

/-- At positions where the probability is +0 the physical value may be
replaced by zero, provided the physical value was finite. -/
theorem Chain.mask {n c w : Nat} {a b b' : Nat → Nat} (h : Chain n a b c w)
    (hb : ∀ i < 16 * n, b i = b' i ∨ a i = 0 ∧ (bf16.ex false (b i)).fin = true) :
    Chain n a b' c w := by
  obtain ⟨z, h0, hn, hz⟩ := h
  refine ⟨z, h0, hn, fun i hi => ⟨(hz i hi).1, fun v hv => (hz i hi).2 v ?_⟩⟩
  refine same_dot (a := fun j => a (16 * i + j)) (b := fun j => b (16 * i + j))
    (a' := fun j => a (16 * i + j)) (b' := fun j => b' (16 * i + j)) ?_ hv
  intro j hj x y hx hy
  rcases hb (16 * i + j) (by omega) with he | ⟨he, hf⟩
  · exact ⟨x, y, hx, by rw [he]; exact hy, .inl rfl⟩
  obtain ⟨u, hu⟩ := Float.Fmt.decode_fin hf
  refine ⟨x, u, hx, hu, .inr ?_⟩
  rw [he, show bf16.decode 0 = some ⟨0, -126, 7⟩ from rfl] at hx
  cases hx
  simp [Term.mul]

/-- A masked key replaced by zeros can contribute zero to both partial
scores. A nonfinite query word would leave that step unspecified. -/
theorem Chain.zero (n : Nat) (a : Nat → Nat) : Chain n a (fun _ => 0) 0 0 := by
  refine ⟨fun _ => 0, rfl, rfl, fun i _ => ⟨show 0 < 2^32 by decide, fun v hv => ?_⟩⟩
  have hz := same_dot (a := fun _ => 0) (b := fun _ => 0) (a' := fun j => a (16 * i + j))
    (b' := fun _ => 0) (c := 0) (w := v) (by
      intro j _ x y _ hy
      change some (⟨0, -126, 7⟩ : Term) = some y at hy
      cases hy
      exact ⟨⟨0, -126, 7⟩, ⟨0, -126, 7⟩, rfl, rfl, .inr (by simp [Term.mul])⟩) hv
  exact Option.some.inj (show some 0 = some v from hz)

end Lachesis.SparseAttention
