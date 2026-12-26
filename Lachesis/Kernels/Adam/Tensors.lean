import Kernels.Adam.Arithmetic
import Kernels.Adam.Decode

/-!
# The tensor transfers

The gradient address adds the chunk offset before scaling. The other
three pointers have already been advanced in the prologue. Both forms
reach the same relative element without wrapping, by the caller's
capacity obligation for that view.
-/

namespace Lachesis.Adam

open Front Flow

variable {ℓ : KLaunch} {d : KDecoded} {t : Fin ℓ.nctas × Fin ℓ.nthreads} {c i j : Nat}

/-- The two forms of address computation at an active index. -/
theorem address_eval (hc : Setup ℓ d) (h : c < count ℓ t.1)
    (hi : i < 4) (hin : c + t.2.val + 512*i < count ℓ t.1) (hj : j < 4) :
    (address i j).eval (values ℓ t c) =
      ptr ℓ (slot ℓ t.1) j + 4 * (first ℓ t.1 + (c + t.2.val + 512*i)) := by
  have := hc.bounds t.1
  have ht : c + t.2.val + 512*i < 2^31 := by omega
  obtain ⟨A,hA,_,he,_⟩ := (hc.tensors _ (hc.used t.1) j hj).2
  have := hc.admits.below _ hA
  have shl (x : Nat) : AluOp.apply (.shl 64) [x,2] = x * 4 % 2^64 := by
    change (x <<< 2) % 2^64 = _
    rw [Nat.shiftLeft_eq]
  unfold address
  split
  · subst j
    simp only [Term.eval, values, index_eval hc h hi, start64_eval hc, cvt_s ht, shl, show (0:Nat) < 4 by decide +kernel, ↓reduceIte]
    simp only [AluOp.apply, ofInt]
    omega
  · simp only [base, Term.eval, values, index_eval hc h hi, start64_eval hc,
      mulWide32 true ht (by decide +kernel : 4 < 2^31), shl, hj, ↓reduceIte]
    simp only [AluOp.apply, ofInt]
    omega

theorem tensor_bytes (hc : Setup ℓ d) (hd : Parameters d)
    (h : c < count ℓ t.1) (hc0 : c % 512 = 0)
    (hi : i < active (count ℓ t.1) c t.2) (hj : j < 4) :
    ∃ fp, (ℓ.env d t.1 t.2).bytes (.sp .global) 4 4 ((address i j).eval (values ℓ t c)) = some fp ∧
      ∀ l ∈ fp, Own ℓ t l := by
  have hi4 : i < 4 := hi.trans_le (min_le_left _ _)
  have hin := (active_iff hi4).mp hi
  rw [address_eval hc h hi4 hin hj]
  have := hc.bounds t.1
  have ht := hc.tid t.2
  obtain ⟨hal,hw⟩ := hc.tensors _ (hc.used t.1) j hj
  have hb := Env.elems_alloc hc.admits hd.2.2.2 (param_space d) t.1 t.2 (k := 4) (m := 1)
    (n := ptr ℓ (slot ℓ t.1) j + 4 * (first ℓ t.1 + (c + t.2.val + 512*i))) (by decide +kernel)
    (KLaunch.Buffer.sub (KLaunch.Written.buffer hw) (by omega) (by omega)) (by omega)
  rw [Env.elems_one, Option.isSome_map] at hb
  obtain ⟨fp,hfp⟩ := Option.isSome_iff_exists.mp hb
  refine ⟨fp,hfp,?_⟩
  intro l hl
  obtain ⟨a,ha⟩ := List.mem_iff_getElem?.mp hl
  obtain ⟨hlen,hget⟩ := Env.bytes_get hfp
  obtain ⟨ha',_⟩ := List.getElem?_eq_some_iff.mp ha
  exact ⟨j,hj,_,hin,by omega,a,by omega,
    KDecoded.global_alloc hd.2.2.2 (param_space d) (hget _ _ ha)⟩

theorem tensors_ok (hc : Setup ℓ d) (hd : Parameters d) (h : c < count ℓ t.1)
    (hc0 : c % 512 = 0) {P : StepOut Loc → Prop} :
    ∀ a ∈ tensors (active (count ℓ t.1) c t.2),
      a.Ok (ℓ.env d t.1 t.2) (values ℓ t c) P (Private d (Own ℓ t)) := by
  intro a ha
  simp only [tensors, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range] at ha
  rcases ha with ⟨i,hi,j,hj,rfl⟩ | ⟨i,hi,j,hj,rfl⟩
  · obtain ⟨fp,hf,ho⟩ := tensor_bytes hc hd h hc0 hi hj
    refine ⟨fp,hf,fun _ _ _ _ => ⟨?_,fits_unknown _ _⟩⟩
    simp only [Private, List.mem_singleton, forall_eq]
    intro _ _ he
    cases he
    exact fun l hl => ⟨fun _ => .inr ⟨ho l hl,rfl⟩,fun h => by cases h⟩
  · obtain ⟨fp,hf,ho⟩ := tensor_bytes hc hd h hc0 hi (show j+1 < 4 by omega)
    refine ⟨fp,hf,fun _ => ?_⟩
    simp only [Private, List.mem_singleton, forall_eq]
    intro _ _ he
    cases he
    exact fun l hl => ⟨(fun h => by cases h), fun _ => ho l hl⟩

end Lachesis.Adam
