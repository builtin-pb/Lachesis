import Kernels.MoeGemm.Contract

/-! # A synthetic high-address launch

The six buffers start at 0x7fe93d200000 (T1550), 2 ^ 30 apart. This checks admission at driver-like addresses. No live vLLM addresses were recorded. -/

namespace Lachesis.MoeGemm
open Front

def real : KLaunch :=
  let at_ (i : Nat) := 0x7fe93d200000 + i * 2 ^ 30
  let maps := sample.maps.zipIdx.map fun ((p, m), i) => (p, { m with base := at_ i })
  { sample with
    args := at_ 5 :: sample.args.tail
    allocs := sample.allocs.zipIdx.map fun (A, i) => { A with base := at_ i }
    maps
    mapOf := fun n => (maps[n]?).map (·.2) }

theorem real_contract : Contract real := by
  have hM : M real = 2048 := rfl
  have hc : ∀ g < 32, tiled real g ≤ 384 := by decide +kernel
  have he : ∀ g < 32, count real g = sent g := by decide +kernel
  have hn : ∀ g < 32, count real g ≤ 384 := by decide +kernel
  have hb : ∀ m : Mat, m.base real = 0x7fe93d200000 + (m.param - 5) * 2 ^ 30 := by intro m; cases m <;> decide +kernel
  refine ⟨rfl, rfl, rfl, rfl, rfl, by decide +kernel, by decide +kernel, ⟨by decide +kernel, ?_⟩, fun g hg => (hc g hg).trans (by decide), fun m => ⟨by cases m <;> decide +kernel, ?_⟩, ⟨by unfold Apart; decide +kernel, fun m hm => ?_⟩, fun m hm => ?_, fun g hg => ?_, fun g hg q hq => ?_⟩
  · exact ⟨_, .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))), by decide +kernel, by decide +kernel, fun _ _ => rfl⟩
  · unfold KLaunch.Buffer; cases m <;> decide +kernel
  · unfold Apart; cases m <;> first | exact absurd rfl hm | decide +kernel
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    · exact ⟨_, .tail _ (.head _), by decide +kernel, by decide +kernel, fun _ _ => rfl⟩
    · exact ⟨_, .tail _ (.tail _ (.tail _ (.head _))), by decide +kernel, by decide +kernel, fun _ _ => rfl⟩
  · refine ⟨_, .head _, ?_, ?_, ?_⟩
    · rw [hb, hM]; simp only [Mat.param]; omega
    · rw [hb, hM]; have := hn g hg; simp only [Mat.param]; omega
    intro j hj
    rw [hb, hM]
    let x := 0x7fe93d200000 + g * 2048 * 7168 - 0x7fe93d200000 + j
    change (if x / 7168 % 2048 < sent (x / 7168 / 2048) then some (0x38 : Fin 256) else none).isSome
    have h := hn g hg
    have hq : x / 7168 / 2048 = g := by unfold x; omega
    have hj' : x / 7168 % 2048 < count real g := by unfold x; omega
    rw [hq, ← he g hg, if_pos hj'] <;> rfl
  · refine ⟨_, .tail _ (.tail _ (.head _)), ?_, ?_, ?_⟩
    · rw [hb, hM]; simp only [Mat.param]; omega
    · rw [hb, hM]; have := hn g hg; simp only [Mat.param]; omega
    intro j hj
    rw [hb, hM]
    let x := (0x7fe93d200000 + 2 * 2 ^ 30) + (14 * g + q) * (4 * 2048) - (0x7fe93d200000 + 2 * 2 ^ 30) + j
    change (if x / 4 % 2048 < sent (x / 8192 / 14) then some (0x7f : Fin 256) else none).isSome
    have h := hn g hg
    have hq' : x / 8192 / 14 = g := by unfold x; omega
    have hj' : x / 4 % 2048 < count real g := by unfold x; omega
    rw [hq', ← he g hg, if_pos hj'] <;> rfl


theorem real_is : ∃ d, decodeKernelText text = .ok d ∧ real.Admits d ∧ Contract real :=
  ⟨_, text.decoded, KLaunch.admits_of_check (by decide +kernel), real_contract⟩
end Lachesis.MoeGemm
#print axioms Lachesis.MoeGemm.real_is
