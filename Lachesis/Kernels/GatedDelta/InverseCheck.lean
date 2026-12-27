import Kernels.GatedDelta.InverseCheck.One0
import Kernels.GatedDelta.InverseCheck.One1
import Kernels.GatedDelta.InverseCheck.One2
import Kernels.GatedDelta.InverseCheck.One3
import Kernels.GatedDelta.InverseCheck.Two0
import Kernels.GatedDelta.InverseCheck.Two1
import Kernels.GatedDelta.InverseCheck.Two2
import Kernels.GatedDelta.InverseCheck.Two3
import Kernels.GatedDelta.InverseCheck.Three0
import Kernels.GatedDelta.InverseCheck.Three1
import Kernels.GatedDelta.InverseCheck.Three2
import Kernels.GatedDelta.InverseCheck.Three3
import Kernels.GatedDelta.InverseCheck.Three4
import Kernels.GatedDelta.InverseCheck.Three5
import Kernels.GatedDelta.InverseCheck.Three6
import Kernels.GatedDelta.InverseCheck.Three7
import Kernels.GatedDelta.InverseCheck.Four0

/-! # Every piece on every lane and stage -/

namespace Lachesis.GatedDelta.Inverse
private theorem lanes {n : Nat} {P : Nat → Nat → Bool} {b : Nat} (h : ((List.range 16).all fun j => (List.range n).all fun a => P (b+j) a) = true) {j a : Nat}
    (hj : j < 16) (ha : a < n) : P (b+j) a = true :=
  List.all_eq_true.1 (List.all_eq_true.1 h j (List.mem_range.2 hj)) a (List.mem_range.2 ha)

theorem all1 {p a : Nat} (hp : p < 128) (ha : a < 5) : check1 p 0 (2*a) = true := by
  obtain ⟨b, j, hb, hj, rfl⟩ : ∃ b j, b < 8 ∧ j < 16 ∧ p = 16*b+j := ⟨p/16, p%16, by omega, by omega, by omega⟩
  interval_cases b
  · exact lanes (P := fun p a => check1 p 0 (2*a)) part1_0_0 hj ha
  · exact lanes (P := fun p a => check1 p 0 (2*a)) part1_1_0 hj ha
  · exact lanes (P := fun p a => check1 p 0 (2*a)) part1_2_0 hj ha
  · exact lanes (P := fun p a => check1 p 0 (2*a)) part1_3_0 hj ha
  · exact lanes (P := fun p a => check1 p 0 (2*a)) part1_4_0 hj ha
  · exact lanes (P := fun p a => check1 p 0 (2*a)) part1_5_0 hj ha
  · exact lanes (P := fun p a => check1 p 0 (2*a)) part1_6_0 hj ha
  · exact lanes (P := fun p a => check1 p 0 (2*a)) part1_7_0 hj ha
theorem all2 {p a : Nat} (hp : p < 128) (ha : a < 3) : check2 p 0 (2*a) = true := by
  obtain ⟨b, j, hb, hj, rfl⟩ : ∃ b j, b < 8 ∧ j < 16 ∧ p = 16*b+j := ⟨p/16, p%16, by omega, by omega, by omega⟩
  interval_cases b
  · exact lanes (P := fun p a => check2 p 0 (2*a)) part2_0_0 hj ha
  · exact lanes (P := fun p a => check2 p 0 (2*a)) part2_1_0 hj ha
  · exact lanes (P := fun p a => check2 p 0 (2*a)) part2_2_0 hj ha
  · exact lanes (P := fun p a => check2 p 0 (2*a)) part2_3_0 hj ha
  · exact lanes (P := fun p a => check2 p 0 (2*a)) part2_4_0 hj ha
  · exact lanes (P := fun p a => check2 p 0 (2*a)) part2_5_0 hj ha
  · exact lanes (P := fun p a => check2 p 0 (2*a)) part2_6_0 hj ha
  · exact lanes (P := fun p a => check2 p 0 (2*a)) part2_7_0 hj ha
theorem all3 {p a : Nat} (hp : p < 128) (ha : a < 15) : check3 p 0 (2*a) = true := by
  obtain ⟨b, j, hb, hj, rfl⟩ : ∃ b j, b < 8 ∧ j < 16 ∧ p = 16*b+j := ⟨p/16, p%16, by omega, by omega, by omega⟩
  obtain ⟨u, v, hu, hv, rfl⟩ : ∃ u v, u < 3 ∧ v < 5 ∧ a = 5*u+v := ⟨a/5, a%5, by omega, by omega, by omega⟩
  interval_cases b <;> interval_cases u
  · simpa using lanes (P := fun p a => check3 p 0 (2*a)) part3_0_0 hj (by omega)
  · exact lanes (P := fun p a => check3 p 0 (2*(5+a))) part3_0_1 hj (by omega)
  · exact lanes (P := fun p a => check3 p 0 (2*(10+a))) part3_0_2 hj (by omega)
  · simpa using lanes (P := fun p a => check3 p 0 (2*a)) part3_1_0 hj (by omega)
  · exact lanes (P := fun p a => check3 p 0 (2*(5+a))) part3_1_1 hj (by omega)
  · exact lanes (P := fun p a => check3 p 0 (2*(10+a))) part3_1_2 hj (by omega)
  · simpa using lanes (P := fun p a => check3 p 0 (2*a)) part3_2_0 hj (by omega)
  · exact lanes (P := fun p a => check3 p 0 (2*(5+a))) part3_2_1 hj (by omega)
  · exact lanes (P := fun p a => check3 p 0 (2*(10+a))) part3_2_2 hj (by omega)
  · simpa using lanes (P := fun p a => check3 p 0 (2*a)) part3_3_0 hj (by omega)
  · exact lanes (P := fun p a => check3 p 0 (2*(5+a))) part3_3_1 hj (by omega)
  · exact lanes (P := fun p a => check3 p 0 (2*(10+a))) part3_3_2 hj (by omega)
  · simpa using lanes (P := fun p a => check3 p 0 (2*a)) part3_4_0 hj (by omega)
  · exact lanes (P := fun p a => check3 p 0 (2*(5+a))) part3_4_1 hj (by omega)
  · exact lanes (P := fun p a => check3 p 0 (2*(10+a))) part3_4_2 hj (by omega)
  · simpa using lanes (P := fun p a => check3 p 0 (2*a)) part3_5_0 hj (by omega)
  · exact lanes (P := fun p a => check3 p 0 (2*(5+a))) part3_5_1 hj (by omega)
  · exact lanes (P := fun p a => check3 p 0 (2*(10+a))) part3_5_2 hj (by omega)
  · simpa using lanes (P := fun p a => check3 p 0 (2*a)) part3_6_0 hj (by omega)
  · exact lanes (P := fun p a => check3 p 0 (2*(5+a))) part3_6_1 hj (by omega)
  · exact lanes (P := fun p a => check3 p 0 (2*(10+a))) part3_6_2 hj (by omega)
  · simpa using lanes (P := fun p a => check3 p 0 (2*a)) part3_7_0 hj (by omega)
  · exact lanes (P := fun p a => check3 p 0 (2*(5+a))) part3_7_1 hj (by omega)
  · exact lanes (P := fun p a => check3 p 0 (2*(10+a))) part3_7_2 hj (by omega)
theorem all4 {p a : Nat} (hp : p < 128) (ha : a < 2) : check4 p 0 (2*a) = true := by
  obtain ⟨b, j, hb, hj, rfl⟩ : ∃ b j, b < 8 ∧ j < 16 ∧ p = 16*b+j := ⟨p/16, p%16, by omega, by omega, by omega⟩
  interval_cases b
  · exact lanes (P := fun p a => check4 p 0 (2*a)) part4_0_0 hj ha
  · exact lanes (P := fun p a => check4 p 0 (2*a)) part4_1_0 hj ha
  · exact lanes (P := fun p a => check4 p 0 (2*a)) part4_2_0 hj ha
  · exact lanes (P := fun p a => check4 p 0 (2*a)) part4_3_0 hj ha
  · exact lanes (P := fun p a => check4 p 0 (2*a)) part4_4_0 hj ha
  · exact lanes (P := fun p a => check4 p 0 (2*a)) part4_5_0 hj ha
  · exact lanes (P := fun p a => check4 p 0 (2*a)) part4_6_0 hj ha
  · exact lanes (P := fun p a => check4 p 0 (2*a)) part4_7_0 hj ha
end Lachesis.GatedDelta.Inverse
