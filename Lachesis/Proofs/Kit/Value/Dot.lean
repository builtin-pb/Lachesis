import Batteries.Tactic.OpenPrivate
import Proofs.Kit.Value.Dot.Products
import Model.Syntax

/-! # Error and finiteness for Blackwell dot products into f32

On a dense path (`Dense`) one chunk holds the `k` products of a step: 16 of two-byte operands, 32 of one-byte ones. Products of operands of magnitude at most 2^16 have total absolute magnitude at most `k * (2^16)^2 = k * 2^32`. Neither truncation in the shared exponent window nor rounding the sum toward zero increases this bound. Even `2^86` such chunks starting at zero stay below `2^126`, safely in the finite range of the `.f32` accumulator.
-/

namespace Lachesis.Numerics

open Lachesis.Float (Fmt f16 f32 Term)

set_option maxRecDepth 2048

theorem dot_zero : (f32.ex false 0).fin = true ∧ ((f32.ex false 0).toRat : ℝ) = 0 := by
  rw [show f32.ex false 0 = Float.Ex.num false 0 1 (-149) from rfl]
  simp [Float.Ex.toRat,Float.Ex.fin]

/-- The range used in the chunk count. Automatic for finite binary16.
For bfloat16 it must be checked before the unscaled accumulation. -/
structure Operand (f : Fmt) (x : Nat) : Prop where
  fin : (f.ex false x).fin = true
  bound : |((f.ex false x).toRat : ℝ)| ≤ 2^16

theorem Operand.half {x : Nat} (h : (f16.ex false x).fin = true) : Operand f16 x := by
  obtain ⟨u,hu⟩ := Float.Fmt.decode_fin h
  exact ⟨h,by rw [(Float.Fmt.abs_decode hu).2]; exact Float.f16_abs hu⟩

variable {f : Fmt} {k : Nat}

/-- The `k` products of format `f` that fill the 32 bytes of one Blackwell chunk, their significands within its window. -/
structure Dense (f : Fmt) (k : Nat) : Prop where
  fill : 8*32/f.bits = k
  pos : 0 < k
  small : k ≤ 64
  frac : f.fracWidth ≤ 12

instance : Decidable (Dense f k) :=
  decidable_of_iff (8*32/f.bits = k ∧ 0 < k ∧ k ≤ 64 ∧ f.fracWidth ≤ 12)
    ⟨fun ⟨a,b,c,d⟩ => ⟨a,b,c,d⟩,fun ⟨a,b,c,d⟩ => ⟨a,b,c,d⟩⟩

private theorem products (xs : List (Nat × Nat))
    (h : ∀ p ∈ xs, Operand f p.1 ∧ Operand f p.2) :
    let ys := xs.map fun p => ((f.ex false p.1).toRat : ℝ) * ((f.ex false p.2).toRat : ℝ)
    ∃ ps, (xs.mapM fun (u,v) => do pure ((← f.decode u).mul (← f.decode v))) = some ps ∧
      (ps.map fun t => (t.sig : ℝ) * 2 ^ (t.exp - t.frac : ℤ)) = ys ∧
      (ys.map abs).sum ≤ (xs.length : ℝ) * 2^32 ∧
      ∀ t ∈ ps, ∃ p ∈ xs, ∃ u v, f.decode p.1 = some u ∧ f.decode p.2 = some v ∧ t = u.mul v := by
  induction xs with
  | nil => exact ⟨[],rfl,rfl,by simp,by simp⟩
  | cons p xs ih =>
    obtain ⟨x,y⟩ := p
    obtain ⟨hx,hy⟩ := h (x,y) (List.mem_cons_self ..)
    obtain ⟨u,hu⟩ := Float.Fmt.decode_fin hx.fin
    obtain ⟨v,hv⟩ := Float.Fmt.decode_fin hy.fin
    obtain ⟨ps,hps,he,hbound,ht⟩ := ih (fun q hq => h q (List.mem_cons_of_mem _ hq))
    refine ⟨u.mul v :: ps,?_,?_,?_,?_⟩
    · rw [List.mapM_cons,hps]
      simp only [hu,hv,Option.bind_eq_bind,Option.bind_some,Option.pure_def]
    · simp only [List.map_cons,he,List.cons.injEq,and_true,Float.Fmt.signed_decode hu,
        Float.Fmt.signed_decode hv,Term.mul,Int.cast_mul,Nat.cast_add]
      rw [show u.exp+v.exp-(u.frac+v.frac : ℤ) = (u.exp-u.frac)+(v.exp-v.frac) by omega,
        zpow_add₀ two_ne_zero,mul_mul_mul_comm]
    · simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one,abs_mul]
      linarith only [hbound,mul_le_mul hx.bound hy.bound (abs_nonneg _) (by positivity)]
    · intro t h'
      rcases List.mem_cons.mp h' with rfl|h'
      · exact ⟨(x,y),List.mem_cons_self ..,u,v,hu,hv,rfl⟩
      obtain ⟨p,hp,hh⟩ := ht t h'
      exact ⟨p,List.mem_cons_of_mem _ hp,hh⟩

/-- Raw magnitude used to choose a shared exponent. -/
noncomputable def place (f : Fmt) (x : ℝ) : ℝ :=
  max |x| (2 ^ (1 - (f.exponentBias : ℤ)))

private theorem pair_place {x y : Nat} {u v : Term} {S B : ℝ}
    (hf : f.fracWidth ≤ 12) (hu : f.decode x = some u) (hv : f.decode y = some v)
    (h : let a := ((f.ex false x).toRat : ℝ)
         let b := ((f.ex false y).toRat : ℝ)
         a ≠ 0 → b ≠ 0 → (2:ℝ)^(-126:ℤ) ≤ S ∧ place f a * place f b ≤ B) :
    (u.mul v).frac ≤ 25 ∧
      ((u.mul v).sig ≠ 0 → (2:ℝ)^(-126:ℤ) ≤ S ∧ (2:ℝ) ^ (u.mul v).exp ≤ B) := by
  obtain ⟨hu',_,ha⟩ := Float.Fmt.decode_place hu
  obtain ⟨hv',_,hb⟩ := Float.Fmt.decode_place hv
  simp only [Term.mul]
  refine ⟨by omega,fun hn => ?_⟩
  obtain ⟨h₁,h₂⟩ := mul_ne_zero_iff.mp hn
  rw [zpow_add₀ two_ne_zero]
  suffices (2:ℝ)^(-126:ℤ) ≤ S ∧ place f ((f.ex false x).toRat : ℝ) * place f ((f.ex false y).toRat : ℝ) ≤ B from
    ⟨this.1,(mul_le_mul ha hb (by positivity) (by positivity)).trans this.2⟩
  apply h
  · rw [Float.Fmt.signed_decode hu]
    exact mul_ne_zero (by exact_mod_cast h₁) (by positivity)
  · rw [Float.Fmt.signed_decode hv]
    exact mul_ne_zero (by exact_mod_cast h₂) (by positivity)

open private List.toChunks.go from Batteries.Data.List.Basic in
/-- A full chunk is not cut. -/
theorem one_chunk {α : Type} {xs : List α} (hlen : xs.length = k) (hk : 0 < k) : xs.toChunks k = [xs] := by
  obtain _|k := k
  · omega
  obtain _|⟨x,xs⟩ := xs
  · simp at hlen
  have go : ∀ (ys : List α) (acc : Array α) (out : Array (List α)), acc.size + ys.length = k+1 → 0 < acc.size →
      List.toChunks.go (k+1) ys acc out = (out.push (acc.toList++ys)).toList := by
    intro ys
    induction ys with
    | nil => intro acc out _ _; unfold List.toChunks.go; simp
    | cons y ys ih =>
      intro acc out len pos
      unfold List.toChunks.go
      simp only [List.length_cons] at len
      rw [ite_eq_right (by simp; omega),ih _ _ (by simp; omega) (by simp)]
      simp
  change List.toChunks.go (k+1) xs #[x] #[] = _
  exact (go xs #[x] #[] (by simpa [Nat.add_comm] using hlen) (by simp)).trans (by simp)

/-- Without block scaling no term anchors a chunk's window beyond `fused`'s own rule (`Key.terms`). -/
theorem plain_anchors (ps : List Term) : (ps.map (·, false)).filter (·.2) = [] := by
  induction ps <;> simp_all

/-- One Blackwell dot product with incoming accumulator c. The
absolute sum bounds the result. For error, B also bounds each active
raw place, allowing the caller to choose a charge for subnormals. -/
theorem dot_error {a b : { xs : List Nat // xs.length = k }} {c : Nat}
    (hf : Dense f k)
    (ha : ∀ w ∈ a.val, Operand f w)
    (hb : ∀ w ∈ b.val, Operand f w)
    (hc : (f32.ex false c).fin = true ∧ |((f32.ex false c).toRat : ℝ)| ≤ 2^126) :
    let xs := a.val.zip b.val
    let ys := xs.map fun p => ((f.ex false p.1).toRat : ℝ) * ((f.ex false p.2).toRat : ℝ)
    let C := ((f32.ex false c).toRat : ℝ)
    ∃ d, dot ⟨.tc,f,f,f32,k,Env.b300,none,false⟩ blackwell [] [] a b c = some d ∧
      (f32.ex false d).fin = true ∧ (ys.map abs).sum ≤ k*2^32 ∧
      |((f32.ex false d).toRat : ℝ)| ≤ |C| + (ys.map abs).sum ∧
      ((∀ y ∈ ys, y = 0) → ((f32.ex false d).toRat : ℝ) = C) ∧
      ∀ S B : ℝ, |C| + (ys.map abs).sum ≤ S → S ≤ B → (∀ p ∈ xs,
         let x := ((f.ex false p.1).toRat : ℝ)
         let y := ((f.ex false p.2).toRat : ℝ)
         x ≠ 0 → y ≠ 0 → (2:ℝ)^(-126:ℤ) ≤ S ∧ place f x * place f y ≤ B) →
        |((f32.ex false d).toRat : ℝ) - (C + ys.sum)| ≤
          k * B / 2^25 + S / 2^23 := by
  intro xs ys C
  obtain ⟨ps,hps,hy,hbound,hprod⟩ := products (a.val.zip b.val) fun p hp =>
    ⟨ha _ (List.of_mem_zip hp).1,hb _ (List.of_mem_zip hp).2⟩
  have hlen := congrArg List.length hy
  rw [List.length_map,List.length_map,List.length_zip,a.property,b.property,min_self] at hlen
  rw [List.length_zip,a.property,b.property,min_self] at hbound
  have hbound' : (ys.map abs).sum ≤ k*2^32 := hbound
  have wide : (k:ℝ) ≤ 64 := by exact_mod_cast hf.small
  obtain ⟨t,ht⟩ := Float.Fmt.decode_fin hc.1
  have hsum := fused_abs 25 (-133) (t::ps)
  generalize he : fused 25 (-133) (t::ps) = z at hsum
  obtain ⟨s,q⟩ := z
  have ha' : (ps.map fun t => (t.sig.natAbs : ℝ) * 2 ^ (t.exp - t.frac : ℤ)) = ys.map abs := by
    unfold ys xs
    rw [← hy,List.map_map]
    apply List.map_congr_left
    intro u _
    simp [abs_mul,abs_of_pos (by positivity : (0:ℝ) < 2 ^ (u.exp - u.frac : ℤ))]
  simp only [List.map_cons,List.sum_cons,← (Float.Fmt.abs_decode ht).2,ha'] at hsum
  have hm : (s.natAbs : ℝ)*2^q ≤ |C| + (ys.map abs).sum := hsum
  obtain ⟨d,hd,hfin,hd',hr,hx⟩ := roundD_error
    (hm.trans_lt (by unfold C; linarith only [hc.2,hbound',wide]))
  refine ⟨d,?_,hfin,hbound',hd'.trans hm,fun idle => ?_,?_⟩
  · simp only [dot,Elt.decode,hps]
    simp only [blackwell,Elt.bits,hf.fill,Key.terms,Option.bind_eq_bind,Option.bind_some,Option.getD_none,
      Nat.div_one,
      one_chunk (show (ps.map (·, false)).length = k by simpa using hlen) hf.pos,
      plain_anchors,List.map_nil,List.foldl_nil,List.map_map,Function.comp_def,List.map_id',
      List.foldlM_cons,List.foldlM_nil,addChunk,Elt.decode,ht,show Elt.fl f32 ≠ Elt.fl f16 by decide,↓reduceIte,he,hd,Option.pure_def]
  · have none : ∀ u ∈ ps, u.sig = 0 := by
      intro u hu
      have := idle ((u.sig : ℝ) * 2 ^ (u.exp - u.frac : ℤ)) (by unfold ys xs; rw [← hy]; exact List.mem_map_of_mem hu)
      exact_mod_cast (mul_eq_zero.mp this).resolve_right (by positivity)
    obtain ⟨frac,low,-⟩ := Float.Fmt.decode_place ht
    have still := fused_zero (F:=25) (lo:=-133) (t:=t) (ps:=ps) (by rw [frac]; decide) (by change -126 ≤ t.exp at low; omega) none
    rw [he] at still
    change (s:ℝ) * 2 ^ q = _ at still
    obtain ⟨small,least⟩ := Float.f32_units ht
    rw [hx t.sig.natAbs (t.exp-t.frac) small least (by
      have := congrArg abs still
      rw [abs_mul,abs_mul,abs_of_pos (by positivity : (0:ℝ) < 2 ^ q),abs_of_pos (by positivity : (0:ℝ) < 2 ^ (t.exp-t.frac : ℤ))] at this
      simpa only [Nat.cast_natAbs,Int.cast_abs] using this),still]
    exact (Float.Fmt.signed_decode ht).symm
  intro S B hs hle hB
  have hpos : 0 ≤ (ys.map abs).sum := List.sum_nonneg fun x hx => by
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp hx
    exact abs_nonneg _
  have hh := product_align (ps:=ps) ht ((le_add_of_nonneg_right hpos).trans (hs.trans hle)) hle fun y hy => by
    obtain ⟨p,hp,u,v,hu,hv,rfl⟩ := hprod y hy
    exact pair_place hf.frac hu hv (hB p hp)
  rw [he] at hh
  obtain ⟨hgrid,herr⟩ := hh
  rw [hlen,hy] at herr
  rw [add_comm (k*B/2^25)]
  exact (abs_sub_le _ ((s:ℝ)*2^q) _).trans (add_le_add
    (hr S (hm.trans hs) hgrid) herr)

/-- Every pair in range determines a unique next finite accumulator through D15. The bound counts prior chunks, independently of the kernel's reduction length. -/
theorem dot_finite {a b : { xs : List Nat // xs.length = k }} {c j : Nat}
    (hf : Dense f k)
    (ha : ∀ w ∈ a.val, Operand f w)
    (hb : ∀ w ∈ b.val, Operand f w)
    (hj : j < 2^86)
    (hc : (f32.ex false c).fin = true ∧ |((f32.ex false c).toRat : ℝ)| ≤ (j : ℝ)*(k*2^32)) :
    ∃ d, dot ⟨.tc,f,f,f32,k,Env.b300,none,false⟩ blackwell [] [] a b c = some d ∧
      (f32.ex false d).fin = true ∧ |((f32.ex false d).toRat : ℝ)| ≤ ((j+1 : Nat) : ℝ)*(k*2^32) := by
  have hj' : (j:ℝ) < 2^86 := by exact_mod_cast hj
  obtain ⟨d,hd,hf,hs,hm,_⟩ := dot_error hf ha hb ⟨hc.1,hc.2.trans (by
    have wide : (k:ℝ) ≤ 64 := by exact_mod_cast hf.small
    calc (j:ℝ)*(k*2^32) ≤ 2^86*(64*2^32) := by gcongr
      _ ≤ 2^126 := by norm_num)⟩
  refine ⟨d,hd,hf,hm.trans ?_⟩
  push_cast
  linarith only [hc.2,hs]

#print axioms dot_zero
#print axioms dot_error
#print axioms dot_finite

end Lachesis.Numerics
