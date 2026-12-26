import Kernels.MegaMoeEightGpus.OwnFront
import Kernels.MegaMoeEightGpus.ToldO
import Kernels.MegaMoeEightGpus.EpiO8

/-! # The first uses that the last part's copies come after: the counts, and the epilogue's rows and scales -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C}
namespace World
/-- An event of a thread is of no unit. -/
theorem own_apart {a b : W.E} {t : Thread k} {r : k.Th × Nat} {j : Nat} {y : Ev Loc} (h : W.H.ev a = .own t r j y) : ¬W.H.SameUnit a b := fun ⟨_, g, _⟩ => by simp [Exec.issueOf, h] at g

/-- **The first use of the counts.** -/
theorem count_early (TN : ToldAll W) (Kn : Experts W) {c o : Nat} (ho : o < 1536) : FirstUse W c o where
  safe := safe_old_counts TN Kn c o ho
  life := fun _ _ h ⟨hm, hl, _, hno⟩ => by obtain ⟨t, i, U, h1, -⟩ := old_count TN Kn h hm hl ho; obtain ⟨⟨_, h2⟩, -⟩ := U.facts (by omega); refine (hno ?_).elim; rw [(home_sm W c o).1]; unfold Exec.originCta; rw [h2]; exact (cta_own h2).trans (by rw [h1])
  address := fun h hm hl => by obtain ⟨t, i, U, -⟩ := old_count TN Kn h hm hl ho; obtain ⟨⟨_, h1⟩, -⟩ := U.facts (by omega); exact cword_address h1
  fenced := fun h hm hl _ _ => by obtain ⟨t, i, U, -⟩ := old_count TN Kn h hm hl ho; exact .inl (U.facts (by omega)).2.2.1
  apart := fun h _ hw _ hl _ _ => by obtain ⟨t, i, U, -⟩ := old_count TN Kn h (.inr hw) hl ho; obtain ⟨⟨_, h1⟩, -⟩ := U.facts (by omega); exact own_apart h1
  both := fun h hr _ hl l hl' => by
    obtain ⟨t, i, U, -⟩ := old_count TN Kn h (.inl hr) hl ho
    obtain ⟨⟨_, h1⟩, -⟩ := U.facts (by omega)
    have h2 : l ∈ (cword k c (o / 4)).map k.byte := by unfold Exec.In at hl'; rw [Exec.fp_own h1] at hl'; exact hl'
    obtain ⟨l0, h3, rfl⟩ := List.mem_map.1 h2
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 h3
    have hj := List.mem_range.1 hj
    exact ⟨4 * (o / 4) + j, by omega, by rw [sm_def]; exact byteOf_own (S := k.S) (o := some k.κ.val) (l := .byte smem (some (c, none)) _) (by intro _ _ h; cases h)⟩

/-- **The first use of the epilogue's rows and scales.** -/
theorem epi_early (TN : ToldAll W) {c o : Nat} (h1 : 30720 ≤ o) (h2 : o < 47104) : FirstUse W c o := by
  have get : ∀ {e : W.E}, Old W e → W.H.IsMemOp e → W.H.In e (sm k c o) → ∃ t i p kd r a, Epi.Use W c o e t i p kd r a := fun {e} h hm hl => by
    obtain ⟨t, i, h3, h4⟩ := h
    exact Epi.use_of TN hl (of_not_init h3) hm (.inl ⟨h1, h2⟩) (.inl fun t' i' h5 => by obtain ⟨rfl, rfl⟩ := Epi.of_one h3 h5; exact h4)
  have cp7 : ∀ {e : W.E} {t : Thread k} {i p r : Nat} {a : Int}, Epi.Use W c o e t i p 7 r a → ¬W.H.Writes e := fun U => by
    obtain ⟨-, i0, ls, v, -, h, -⟩ := U.cp rfl
    simp [Exec.Writes, Exec.acc?, h, Op.writes]
  refine ⟨Epi.safe_old TN h1 h2, fun _ _ h ⟨hm, hl, _, hno⟩ => ?_, fun h hm hl => ?_, fun {e f t' r' j'} h hm hl hf hc => ?_, fun h _ hw _ hl _ _ => ?_, fun h hr hw hl => ?_⟩
  · obtain ⟨t, i, p, kd, r, a, U⟩ := get h hm hl
    exact (hno (U.data.2.2.trans (home_sm W c o).1.symm)).elim
  · obtain ⟨t, i, p, kd, r, a, U⟩ := get h hm hl; exact U.address
  · obtain ⟨t, i, p, kd, r, a, U⟩ := get h hm hl
    by_cases h8 : kd < 7
    · obtain ⟨_, _, -, -, g⟩ := U.ordinary h8; exact .inl g
    · obtain rfl := U.kind7 h8
      obtain ⟨jf, f0, -, -, -, hf0, -, g⟩ := U.fenced
      have hc0 : W.H.ctaOf f0 = W.H.ctaOf f := (cta_own hf0).trans ((congrArg (Prod.mk _) (U.cta.trans hc.symm)).trans (cta_own hf).symm)
      right
      unfold ProxyFence at g ⊢
      rw [hf0] at g; rw [hf, ← hc0]
      exact ⟨g.1, rfl, g.2.2⟩
  · obtain ⟨t, i, p, kd, r, a, U⟩ := get h (.inr hw) hl
    by_cases h8 : kd < 7
    · obtain ⟨_, _, g, -⟩ := U.ordinary h8; exact own_apart g
    · obtain rfl := U.kind7 h8; exact (cp7 U hw).elim
  · obtain ⟨t, i, p, kd, r, a, U⟩ := get h (.inr hw) hl
    exfalso
    by_cases h8 : kd < 7
    · obtain ⟨-, n, -, -, -, y, h3, hd⟩ := U.own h8
      rcases hd with ⟨-, z, rfl⟩ | ⟨-, v, rfl⟩
      · simp [Exec.Reads, Exec.acc?, h3, Op.reads, Op.mapR] at hr
      · simp [Exec.Writes, Exec.acc?, h3, Op.writes, Op.mapR] at hw
    · obtain rfl := U.kind7 h8; exact cp7 U hw

/-- **The first 114,688 bytes of a block's array are safe**, given the first use of the stages of tokens. -/
theorem front (TN : ToldAll W) (F : Fetched W) (Kn : Experts W) (T : ∀ c o, 47104 ≤ o → o < 114688 → FirstUse W c o) : (∀ c, ∀ o < 114688, FirstUse W c o) ∧ SafeSm W 0 114688 := by
  have E : ∀ c, ∀ o < 114688, FirstUse W c o := fun c o ho => by
    by_cases h1 : o < 1536
    · exact count_early TN Kn h1
    by_cases h2 : o < 30720
    · exact row_early TN F (by omega) h2
    by_cases h3 : o < 47104
    · exact epi_early TN (by omega) h3
    · exact T c o (by omega) ho
  exact ⟨E, front_of TN F E⟩
end World
end Lachesis.MegaMoeEightGpus
