import Proofs.Router.Contract

/-!
# Concrete launches of the router

Both use 128-token tiles, no expert parallelism and IntFastDiv(8).
The helper arguments to the division, the pipeline scratch pointers
and the partition metadata are immaterial to this entry.
-/

namespace Lachesis.Router
open Front

/-- A 64 KiB zero-filled allocation, with views 4 KiB apart. Two tokens,
one appended expert, BF16 bias, scale 1 and the runner's epsilon. -/
def sample : KLaunch :=
  let addr := fun i : Nat => 2^34 + i * 4096
  let arg := 256 + addr 0 * 256^8 + addr 1 * 256^72 + addr 2 * 256^88 +
    2 * 256^96 + 256 * 256^100 + 7 * 256^104 + 128 * 256^108 + 256 * 256^120 +
    256^124 + 2 * 256^132 + 9 * 256^136 + addr 3 * 256^144 +
    addr 4 * 256^168 + addr 5 * 256^176 + 1052672 * 256^184 + 8 * 256^188 +
    32 * 256^192 + 4 * 256^196 + 8 * 256^200 + 0x80000001 * 256^204 + 2 * 256^208 +
    256^212 + 0x3f800000 * 256^216 + 0x1e3ce508 * 256^220
  { grid := (2,1,1), block := (256,1,1), dyn := 0, arch := 100, args := [arg],
    allocs := [⟨2^34, 65536, fun _ => some 0⟩] }

/-- The standalone binding can request this batch. It has no bias,
replay or fused experts. The 16 GiB allocation contains the histogram
at its start, then disjoint workspace and output views 512 MiB apart,
and the 8 GiB + 1024 byte logit array starting 4 GiB into the allocation.
The tile size gives 524542 CTAs and 67141376 padded entries in the
subsequent pipeline (runner.h:102–135). -/
def oversized : KLaunch :=
  let addr := fun i : Nat => 2^34 + i * 2^29
  let arg := 256 + addr 0 * 256^8 + (addr 0 + 4096) * 256^16 + addr 1 * 256^24 +
    addr 2 * 256^40 + addr 3 * 256^48 + addr 4 * 256^56 + (addr 0 + 8192) * 256^64 +
    addr 5 * 256^72 + addr 8 * 256^88 + 8388609 * 256^96 + 256 * 256^100 +
    7 * 256^104 + 128 * 256^108 + 256 * 256^120 + 8388609 * 256^132 + 8 * 256^136 +
    addr 6 * 256^168 + 1052672 * 256^184 + 8 * 256^188 + 32 * 256^192 + 4 * 256^196 +
    8 * 256^200 + 0x80000001 * 256^204 + 2 * 256^208 + 256^212 +
    0x3f800000 * 256^216 + 0x1e3ce508 * 256^220
  { grid := (8388609,1,1), block := (256,1,1), dyn := 0, arch := 100, args := [arg],
    allocs := [⟨2^34, 2^34, fun _ => some 0⟩] }

theorem Decoded.global_miss {d : KDecoded} (hd : Decoded d) (c t al : Nat) {n : Nat}
    (lo : 2^33 ≤ n) : d.V.locate c t .global al n = none := by
  obtain ⟨_,_,_,_,⟨_,_,_,_,_,hg⟩,_⟩ := hd
  cases hx : d.V.locate c t .global al n with
  | none => rfl
  | some l =>
    unfold Vars.locate at hx
    obtain ⟨v,hv,hloc⟩ := List.exists_of_findSome?_eq_some hx
    obtain ⟨hm,hs⟩ := List.mem_filter.mp hv
    have hvb := hg v hm (by simpa using hs)
    simp [show ¬ n < v.base + v.size by omega] at hloc

private theorem admitted {d : KDecoded} (h : Decoded d) {n size arg : Nat}
    (hn : 0 < n ∧ n < 2^31) (hs : size ≤ 2^34) (ha : arg < 256^224)
    (hl : (PTX.checkLaunchDirectives [] ⟨(n,1,1),(256,1,1),some (1,1,1)⟩).toOption = some (1,1,1)) :
    KLaunch.Admits {
      grid := (n,1,1), block := (256,1,1), dyn := 0, arch := 100,
      args := [arg], allocs := [⟨2^34, size, fun _ => some 0⟩] } d := by
  have miss := h.global_miss
  obtain ⟨hc,_,hd,_,⟨hp,_⟩,_⟩ := h
  refine ⟨⟨hn.2,by simp⟩, by simp, by rw [hp]; rfl, ?_, ?_, ?_, ?_,
    .nil, by simp, ?_⟩
  · rw [hp]
    intro p n he
    simp only [List.zip_cons_cons, List.zip_nil_left, List.mem_singleton, Prod.mk.injEq] at he
    obtain ⟨rfl,rfl⟩ := he
    exact ha
  · intro A hA
    simp only [List.mem_singleton] at hA
    subst A; change 2^34 + size ≤ 2^64; omega
  · intro i j A B hi hj ne
    have h1 := (List.getElem?_eq_some_iff.mp hi).choose
    have h2 := (List.getElem?_eq_some_iff.mp hj).choose
    change i < 1 at h1
    change j < 1 at h2
    omega
  · intro A hA c t n lo hi
    simp only [List.mem_singleton] at hA
    subst A
    change 2^34 ≤ n at lo
    change n < 2^34 + size at hi
    have hl : n < sharedGeneric := by unfold sharedGeneric; omega
    have hl' : n < localGeneric := by unfold localGeneric; omega
    simp only [Vars.locateIn_generic, Nat.not_le_of_lt hl, Nat.not_le_of_lt hl', false_and, ↓reduceIte,
      d.vars_locate _ (sp := .global) (by decide)]
    exact miss _ _ _ (by omega)
  · rw [hd,hc]; exact ⟨hl,rfl⟩

/-- The pinned entry admits a concrete launch. -/
theorem contract_sat : ∃ d, decodeKernelText text = .ok d ∧ Contract sample d := by
  obtain ⟨d,hd⟩ := decodes
  refine ⟨d,hd,⟨admitted (Decoded.of hd) (by decide) (by decide) (by decide +kernel)
    (by decide +kernel), rfl, rfl, rfl, rfl, rfl, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    ?_, ?_, ?_⟩,by decide +kernel⟩
  · intro x _
    refine ⟨?_, sample.allocs[0]'(by decide +kernel), List.mem_cons_self, ?_, ?_⟩ <;>
      cases x <;> decide +kernel
  · intro x _ _
    refine ⟨sample.allocs[0]'(by decide +kernel), List.mem_cons_self, ?_, ?_, fun _ _ => rfl⟩ <;>
      cases x <;> decide +kernel
  · intro x y
    cases x <;> cases y <;> unfold Apart <;> decide +kernel

theorem oversized_launch {d : KDecoded} (hd : decodeKernelText text = .ok d) :
    Launch oversized d ∧ ¬Contract oversized d := by
  refine ⟨⟨admitted (Decoded.of hd) (by decide) (by decide) (by decide +kernel)
    (by decide +kernel), rfl, rfl, rfl, rfl, rfl, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    ?_, ?_, ?_⟩,fun hc => absurd hc.stride (by decide +kernel)⟩
  · intro x
    suffices ptr oversized x ≠ 0 → ptr oversized x % width oversized x = 0 ∧
        2^34 ≤ ptr oversized x ∧ ptr oversized x + bytes oversized x ≤ 2^34 + 2^34 by
      intro h
      exact ⟨(this h).1,_,List.mem_cons_self,(this h).2⟩
    cases x <;> decide +kernel
  · intro x hx hp
    cases x <;> simp [Tensor.input] at hx
    · exact ⟨_,List.mem_cons_self,by decide +kernel,by decide +kernel,fun _ _ => rfl⟩
    · exact False.elim (hp (by decide +kernel))
  · intro x y
    cases x <;> cases y <;> unfold Apart <;> decide +kernel

#print axioms contract_sat
#print axioms oversized_launch

end Lachesis.Router
