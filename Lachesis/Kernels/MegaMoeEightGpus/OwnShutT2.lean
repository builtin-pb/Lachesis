import Kernels.MegaMoeEightGpus.OwnShutA
import Kernels.MegaMoeEightGpus.OwnShutB

/-! # Which lines use the rows' places, the barriers there, and the last part's bytes -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World

set_option maxRecDepth 100000

theorem clr {p : Nat} (hp : p < tlen) : shutL clear3 allUse p = true := by
  have hp : p < 6503 := hp
  by_cases h0 : p < 1192
  · exact shutFrom_at clr0 (by omega) (by omega)
  by_cases h1 : p < 1283
  · exact shutFrom_at clr1 (by omega) (by omega)
  by_cases h2 : p < 1486
  · exact shutFrom_at clr2 (by omega) (by omega)
  by_cases h3 : p < 1603
  · exact shutFrom_at clr3 (by omega) (by omega)
  by_cases h4 : p < 1646
  · exact shutFrom_at clr4 (by omega) (by omega)
  by_cases h5 : p < 1796
  · exact shutFrom_at clr5 (by omega) (by omega)
  by_cases h6 : p < 1859
  · exact shutFrom_at clr6 (by omega) (by omega)
  by_cases h7 : p < 2099
  · exact shutFrom_at clr7 (by omega) (by omega)
  by_cases h8 : p < 2474
  · exact shutFrom_at clr8 (by omega) (by omega)
  by_cases h9 : p < 2666
  · exact shutFrom_at clr9 (by omega) (by omega)
  by_cases h10 : p < 3107
  · exact shutFrom_at clr10 (by omega) (by omega)
  by_cases h11 : p < 3207
  · exact shutFrom_at clr11 (by omega) (by omega)
  by_cases h12 : p < 3447
  · exact shutFrom_at clr12 (by omega) (by omega)
  by_cases h13 : p < 3929
  · exact shutFrom_at clr13 (by omega) (by omega)
  by_cases h14 : p < 4023
  · exact shutFrom_at clr14 (by omega) (by omega)
  by_cases h15 : p < 4355
  · exact shutFrom_at clr15 (by omega) (by omega)
  by_cases h16 : p < 4481
  · exact shutFrom_at clr16 (by omega) (by omega)
  by_cases h17 : p < 4540
  · exact shutFrom_at clr17 (by omega) (by omega)
  by_cases h18 : p < 4582
  · exact shutFrom_at clr18 (by omega) (by omega)
  by_cases h19 : p < 4903
  · exact shutFrom_at clr19 (by omega) (by omega)
  by_cases h20 : p < 5033
  · exact shutFrom_at clr20 (by omega) (by omega)
  by_cases h21 : p < 5090
  · exact shutFrom_at clr21 (by omega) (by omega)
  by_cases h22 : p < 5122
  · exact shutFrom_at clr22 (by omega) (by omega)
  by_cases h23 : p < 5285
  · exact shutFrom_at clr23 (by omega) (by omega)
  by_cases h24 : p < 5386
  · exact shutFrom_at clr24 (by omega) (by omega)
  by_cases h25 : p < 5532
  · exact shutFrom_at clr25 (by omega) (by omega)
  by_cases h26 : p < 5700
  · exact shutFrom_at clr26 (by omega) (by omega)
  exact shutFrom_at clr27 (by omega) (by omega)

theorem fewL : (allUse.all fun p => shutL (clearB 1536 30720) (rowUse ++ lastUse) p && shutL (clearB 229440 229472) mbA p && shutL (clearB 229600 229728) mbB p) = true := by decide +kernel

/-- What the tables say of a region: each line of the text is of `Ls`, or what is tried of it is clear of the region. -/
abbrev Shut (lo hi : Nat) (Ls : List Nat) : Prop := ∀ p < tlen, p ∈ Ls ∨ ∃ Z : Nat → Nat → Bool, (∀ n v, Z n v = true → clearB lo hi n v = true) ∧ shutL Z [] p = true
theorem shut_of {lo hi : Nat} {Ls : List Nat} (hZ : ∀ n v, clear3 n v = true → clearB lo hi n v = true) (hf : ∀ p ∈ allUse, shutL (clearB lo hi) Ls p = true) : Shut lo hi Ls := fun p hp => by
  rcases shutL_iff.1 (clr hp) with h | h
  · rcases shutL_iff.1 (hf p h) with h | h
    · exact .inl h
    · exact .inr ⟨_, fun _ _ h => h, h⟩
  · exact .inr ⟨_, hZ, h⟩
theorem fewL_at {p : Nat} (h : p ∈ allUse) : (shutL (clearB 1536 30720) (rowUse ++ lastUse) p = true ∧ shutL (clearB 229440 229472) mbA p = true) ∧ shutL (clearB 229600 229728) mbB p = true := by
  have := List.all_eq_true.1 fewL p h
  rwa [Bool.and_eq_true, Bool.and_eq_true] at this
theorem shutsR : Shut 1536 30720 (rowUse ++ lastUse) := shut_of (fun _ _ h => (clear3_ok h).1) fun _ h => (fewL_at h).1.1
theorem shutsA : Shut 229440 229472 mbA := shut_of (fun _ _ h => (clear3_ok h).2.1) fun _ h => (fewL_at h).1.2
theorem shutsB : Shut 229600 229728 mbB := shut_of (fun _ _ h => (clear3_ok h).2.2) fun _ h => (fewL_at h).2

/-- Behind barrier 1's last use nobody else is at the first 114,688 bytes; the lines before are left open, and the epilogue's side ways. -/
theorem lowL : Shut 0 114688 (List.range 5804 ++ lastUse ++ (List.range 11).map (6492 + ·)) := fun p hp => by
  have hp : p < 6503 := hp
  by_cases h : p < 5804
  · exact .inl (List.mem_append_left _ (List.mem_append_left _ (List.mem_range.2 h)))
  by_cases h1 : 6492 ≤ p
  · exact .inl (List.mem_append_right _ (List.mem_map.2 ⟨p - 6492, List.mem_range.2 (by omega), by omega⟩))
  have key : shutL (clearB 0 114688) lastUse p = true := by
    by_cases h2 : p < 6060
    · exact shutFrom_at lowL1 (by omega) (by omega)
    by_cases h3 : p < 6170
    · exact shutFrom_at lowL2 (by omega) (by omega)
    by_cases h4 : p < 6280
    · exact shutFrom_at lowL3 (by omega) (by omega)
    · exact shutFrom_at lowL4 (by omega) (by omega)
  rcases shutL_iff.1 key with h2 | h2
  · exact .inl (List.mem_append_left _ (List.mem_append_right _ h2))
  · exact .inr ⟨_, fun _ _ h => h, h2⟩
end Lachesis.MegaMoeEightGpus
