import Kernels.GatedDelta.StateCheck.One0
import Kernels.GatedDelta.StateCheck.Two0
import Kernels.GatedDelta.StateCheck.Two1
import Kernels.GatedDelta.StateCheck.Two2
import Kernels.GatedDelta.StateCheck.Two3
import Kernels.GatedDelta.StateCheck.Two4
import Kernels.GatedDelta.StateCheck.Two5
import Kernels.GatedDelta.StateCheck.Two6
import Kernels.GatedDelta.StateCheck.Two7
import Kernels.GatedDelta.StateCheck.Three0
import Kernels.GatedDelta.StateCheck.Three1
import Kernels.GatedDelta.StateCheck.Four0
import Kernels.GatedDelta.StateCheck.Five0
import Kernels.GatedDelta.StateCheck.Five1
import Kernels.GatedDelta.StateCheck.Five2
import Kernels.GatedDelta.StateCheck.Five3
import Kernels.GatedDelta.StateCheck.Six0
import Kernels.GatedDelta.StateCheck.Seven0
import Kernels.GatedDelta.StateCheck.Seven1
import Kernels.GatedDelta.StateCheck.Seven2
import Kernels.GatedDelta.StateCheck.Seven3
import Kernels.GatedDelta.StateCheck.Eight0
import Kernels.GatedDelta.StateCheck.Nine0
import Kernels.GatedDelta.StateCheck.Nine1

/-! # Every piece on every lane and stage -/

namespace Lachesis.GatedDelta.State
private theorem lanes {n : Nat} {P : Nat → Nat → Bool} {b : Nat} (h : ((List.range 16).all fun j => (List.range n).all fun a => P (b+j) a) = true) {j a : Nat}
    (hj : j < 16) (ha : a < n) : P (b+j) a = true :=
  List.all_eq_true.1 (List.all_eq_true.1 h j (List.mem_range.2 hj)) a (List.mem_range.2 ha)

theorem all1 {p a : Nat} (hp : p < 128) (ha : a < 10) : check1 p 0 a = true := by
  obtain ⟨b, j, hb, hj, rfl⟩ : ∃ b j, b < 8 ∧ j < 16 ∧ p = 16*b+j := ⟨p/16, p%16, by omega, by omega, by omega⟩
  interval_cases b
  · exact lanes (P := fun p a => check1 p 0 a) part1_0_0 hj ha
  · exact lanes (P := fun p a => check1 p 0 a) part1_1_0 hj ha
  · exact lanes (P := fun p a => check1 p 0 a) part1_2_0 hj ha
  · exact lanes (P := fun p a => check1 p 0 a) part1_3_0 hj ha
  · exact lanes (P := fun p a => check1 p 0 a) part1_4_0 hj ha
  · exact lanes (P := fun p a => check1 p 0 a) part1_5_0 hj ha
  · exact lanes (P := fun p a => check1 p 0 a) part1_6_0 hj ha
  · exact lanes (P := fun p a => check1 p 0 a) part1_7_0 hj ha
theorem all2 {p a : Nat} (hp : p < 128) (ha : a < 2) : check2 p 0 a = true := by
  obtain ⟨b, j, hb, hj, rfl⟩ : ∃ b j, b < 8 ∧ j < 16 ∧ p = 16*b+j := ⟨p/16, p%16, by omega, by omega, by omega⟩
  interval_cases b
  · exact lanes (P := fun p a => check2 p 0 a) part2_0_0 hj ha
  · exact lanes (P := fun p a => check2 p 0 a) part2_1_0 hj ha
  · exact lanes (P := fun p a => check2 p 0 a) part2_2_0 hj ha
  · exact lanes (P := fun p a => check2 p 0 a) part2_3_0 hj ha
  · exact lanes (P := fun p a => check2 p 0 a) part2_4_0 hj ha
  · exact lanes (P := fun p a => check2 p 0 a) part2_5_0 hj ha
  · exact lanes (P := fun p a => check2 p 0 a) part2_6_0 hj ha
  · exact lanes (P := fun p a => check2 p 0 a) part2_7_0 hj ha
theorem all3 {p a : Nat} (hp : p < 128) (ha : a < 5) : check3 p 0 a = true := by
  obtain ⟨b, j, hb, hj, rfl⟩ : ∃ b j, b < 8 ∧ j < 16 ∧ p = 16*b+j := ⟨p/16, p%16, by omega, by omega, by omega⟩
  interval_cases b
  · exact lanes (P := fun p a => check3 p 0 a) part3_0_0 hj ha
  · exact lanes (P := fun p a => check3 p 0 a) part3_1_0 hj ha
  · exact lanes (P := fun p a => check3 p 0 a) part3_2_0 hj ha
  · exact lanes (P := fun p a => check3 p 0 a) part3_3_0 hj ha
  · exact lanes (P := fun p a => check3 p 0 a) part3_4_0 hj ha
  · exact lanes (P := fun p a => check3 p 0 a) part3_5_0 hj ha
  · exact lanes (P := fun p a => check3 p 0 a) part3_6_0 hj ha
  · exact lanes (P := fun p a => check3 p 0 a) part3_7_0 hj ha
theorem all4 {p a : Nat} (hp : p < 128) (ha : a < 6) : check4 p 0 a = true := by
  obtain ⟨b, j, hb, hj, rfl⟩ : ∃ b j, b < 8 ∧ j < 16 ∧ p = 16*b+j := ⟨p/16, p%16, by omega, by omega, by omega⟩
  interval_cases b
  · exact lanes (P := fun p a => check4 p 0 a) part4_0_0 hj ha
  · exact lanes (P := fun p a => check4 p 0 a) part4_1_0 hj ha
  · exact lanes (P := fun p a => check4 p 0 a) part4_2_0 hj ha
  · exact lanes (P := fun p a => check4 p 0 a) part4_3_0 hj ha
  · exact lanes (P := fun p a => check4 p 0 a) part4_4_0 hj ha
  · exact lanes (P := fun p a => check4 p 0 a) part4_5_0 hj ha
  · exact lanes (P := fun p a => check4 p 0 a) part4_6_0 hj ha
  · exact lanes (P := fun p a => check4 p 0 a) part4_7_0 hj ha
theorem all5 {p a : Nat} (hp : p < 128) (ha : a < 1) : check5 p 0 a = true := by
  obtain ⟨b, j, hb, hj, rfl⟩ : ∃ b j, b < 8 ∧ j < 16 ∧ p = 16*b+j := ⟨p/16, p%16, by omega, by omega, by omega⟩
  interval_cases b
  · exact lanes (P := fun p a => check5 p 0 a) part5_0_0 hj ha
  · exact lanes (P := fun p a => check5 p 0 a) part5_1_0 hj ha
  · exact lanes (P := fun p a => check5 p 0 a) part5_2_0 hj ha
  · exact lanes (P := fun p a => check5 p 0 a) part5_3_0 hj ha
  · exact lanes (P := fun p a => check5 p 0 a) part5_4_0 hj ha
  · exact lanes (P := fun p a => check5 p 0 a) part5_5_0 hj ha
  · exact lanes (P := fun p a => check5 p 0 a) part5_6_0 hj ha
  · exact lanes (P := fun p a => check5 p 0 a) part5_7_0 hj ha
theorem all6 {p a : Nat} (hp : p < 128) (ha : a < 3) : check6 p 0 a = true := by
  obtain ⟨b, j, hb, hj, rfl⟩ : ∃ b j, b < 8 ∧ j < 16 ∧ p = 16*b+j := ⟨p/16, p%16, by omega, by omega, by omega⟩
  interval_cases b
  · exact lanes (P := fun p a => check6 p 0 a) part6_0_0 hj ha
  · exact lanes (P := fun p a => check6 p 0 a) part6_1_0 hj ha
  · exact lanes (P := fun p a => check6 p 0 a) part6_2_0 hj ha
  · exact lanes (P := fun p a => check6 p 0 a) part6_3_0 hj ha
  · exact lanes (P := fun p a => check6 p 0 a) part6_4_0 hj ha
  · exact lanes (P := fun p a => check6 p 0 a) part6_5_0 hj ha
  · exact lanes (P := fun p a => check6 p 0 a) part6_6_0 hj ha
  · exact lanes (P := fun p a => check6 p 0 a) part6_7_0 hj ha
theorem all7 {p a : Nat} (hp : p < 128) (ha : a < 1) : check7 p 0 a = true := by
  obtain ⟨b, j, hb, hj, rfl⟩ : ∃ b j, b < 8 ∧ j < 16 ∧ p = 16*b+j := ⟨p/16, p%16, by omega, by omega, by omega⟩
  interval_cases b
  · exact lanes (P := fun p a => check7 p 0 a) part7_0_0 hj ha
  · exact lanes (P := fun p a => check7 p 0 a) part7_1_0 hj ha
  · exact lanes (P := fun p a => check7 p 0 a) part7_2_0 hj ha
  · exact lanes (P := fun p a => check7 p 0 a) part7_3_0 hj ha
  · exact lanes (P := fun p a => check7 p 0 a) part7_4_0 hj ha
  · exact lanes (P := fun p a => check7 p 0 a) part7_5_0 hj ha
  · exact lanes (P := fun p a => check7 p 0 a) part7_6_0 hj ha
  · exact lanes (P := fun p a => check7 p 0 a) part7_7_0 hj ha
theorem all8 {p a : Nat} (hp : p < 128) (ha : a < 4) : check8 p 0 a = true := by
  obtain ⟨b, j, hb, hj, rfl⟩ : ∃ b j, b < 8 ∧ j < 16 ∧ p = 16*b+j := ⟨p/16, p%16, by omega, by omega, by omega⟩
  interval_cases b
  · exact lanes (P := fun p a => check8 p 0 a) part8_0_0 hj ha
  · exact lanes (P := fun p a => check8 p 0 a) part8_1_0 hj ha
  · exact lanes (P := fun p a => check8 p 0 a) part8_2_0 hj ha
  · exact lanes (P := fun p a => check8 p 0 a) part8_3_0 hj ha
  · exact lanes (P := fun p a => check8 p 0 a) part8_4_0 hj ha
  · exact lanes (P := fun p a => check8 p 0 a) part8_5_0 hj ha
  · exact lanes (P := fun p a => check8 p 0 a) part8_6_0 hj ha
  · exact lanes (P := fun p a => check8 p 0 a) part8_7_0 hj ha
theorem all9 {p a : Nat} (hp : p < 128) (ha : a < 2) : check9 p 0 a = true := by
  obtain ⟨b, j, hb, hj, rfl⟩ : ∃ b j, b < 8 ∧ j < 16 ∧ p = 16*b+j := ⟨p/16, p%16, by omega, by omega, by omega⟩
  interval_cases b
  · exact lanes (P := fun p a => check9 p 0 a) part9_0_0 hj ha
  · exact lanes (P := fun p a => check9 p 0 a) part9_1_0 hj ha
  · exact lanes (P := fun p a => check9 p 0 a) part9_2_0 hj ha
  · exact lanes (P := fun p a => check9 p 0 a) part9_3_0 hj ha
  · exact lanes (P := fun p a => check9 p 0 a) part9_4_0 hj ha
  · exact lanes (P := fun p a => check9 p 0 a) part9_5_0 hj ha
  · exact lanes (P := fun p a => check9 p 0 a) part9_6_0 hj ha
  · exact lanes (P := fun p a => check9 p 0 a) part9_7_0 hj ha
end Lachesis.GatedDelta.State
