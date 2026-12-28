import Kernels.SpeculativeTree.Contract

/-! # Launch indices and memory lifetimes -/

namespace Lachesis.SpeculativeTree
open Front

theorem memory_cache {j i : Nat} (h : i < 3) : memory j i = i := by simp [memory, h]

theorem memory_eq {j k i l : Nat} (h : memory j i = memory k l) :
    i = l ∧ (i < 3 ∨ j = k) := by
  unfold memory at h
  split at h <;> split at h <;> try omega
  have he := congrArg Nat.unpair (Nat.add_left_cancel h)
  simp only [Nat.unpair_pair, Prod.mk.injEq] at he
  omega

theorem memory_inj (j : Nat) : Function.Injective (memory j) :=
  fun _ _ h => (memory_eq h).1

namespace Stream
variable {S : Launches} {ds : List KDecoded} {n : Nat} {calls : Nat → Batch}
  (h : Stream S ds n calls)
include h

theorem index {i : Nat} (hi : i < S.launches.length) : i/3 < n := by
  have := h.1
  omega

theorem at_index {i : Nat} (hi : i < S.launches.length) :
    let g := S.launches[i]
    g.device = 0 ∧ g.ℓ.arch = Env.b300 ∧ g.multi = [] ∧ g.ℓ.maps = [] ∧
    g.ℓ.cluster = (1,1,1) ∧ g.memory = memory (i/3) ∧
    g.prereqs = List.range (3*(i/3)) ∧ g.inFlight = List.range' (3*(i/3)) (i%3) ∧
    ds[i%3]? = some g.d := by
  obtain ⟨_, a, b, c, ha, hb, hc, hd, call⟩ := h.2 _ (h.index hi)
  have hin : S.launches[i] ∈ [a,b,c] ∧
      S.launches[i].inFlight = List.range' (3*(i/3)) (i%3) ∧
      ds[i%3]? = some S.launches[i].d := by
    rw [hd]
    rcases show i%3 = 0 ∨ i%3 = 1 ∨ i%3 = 2 by omega with r | r | r
    · rw [show 3*(i/3) = i by omega, List.getElem?_eq_getElem hi, Option.some.injEq] at ha
      rw [ha, r]
      exact ⟨by simp, call.pdl.1, rfl⟩
    · rw [show 3*(i/3)+1 = i by omega, List.getElem?_eq_getElem hi, Option.some.injEq] at hb
      rw [hb, r]
      exact ⟨by simp, call.pdl.2.1, rfl⟩
    · rw [show 3*(i/3)+2 = i by omega, List.getElem?_eq_getElem hi, Option.some.injEq] at hc
      rw [hc, r]
      exact ⟨by simp, call.pdl.2.2, rfl⟩
  obtain ⟨ha, hb, hc, hd⟩ := call.device _ hin.1
  obtain ⟨he, hf, _⟩ := call.ordinary _ hin.1
  exact ⟨ha, hb, hc, hd, he, hf, call.stream _ hin.1, hin.2⟩

theorem before {i j : Nat} (hi : i < S.launches.length) :
    j ∈ S.launches[i].prereqs ↔ j/3 < i/3 := by
  rw [(h.at_index hi).2.2.2.2.2.2.1, List.mem_range]
  omega

theorem flight {i j : Nat} (hi : i < S.launches.length) :
    j ∈ S.launches[i].inFlight ↔ j/3 = i/3 ∧ j < i := by
  rw [(h.at_index hi).2.2.2.2.2.2.2.1, List.mem_range']
  simp only [one_mul]
  constructor
  · rintro ⟨l, hl, rfl⟩
    omega
  · intro h
    exact ⟨j%3, by omega, by omega⟩

end Stream
end Lachesis.SpeculativeTree
