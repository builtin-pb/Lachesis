import Kernels.MegaMoe.LoadU

/-! # The lines that update a word lie outside a block's data -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World Iv

set_option maxRecDepth 100000

/-- The lines that may do more to shared memory than store a number. -/
def objLine (p : Nat) : Bool := match (line p).2 with
  | .atom .. | .red .. | .arrive .. | .mbInit .. | .alloc .. => true
  | _ => false
def objLs : List Nat := [135, 146, 168, 170, 172, 174, 176, 178, 180, 182, 184, 186, 189, 192, 194, 196, 199, 201, 203, 205, 207, 209, 211, 213, 215, 217, 219, 221, 223, 225, 227, 229, 231, 234, 236, 238, 273, 292, 306, 326, 457, 573, 727, 845, 889, 1132, 1155, 1163, 1287, 1309, 1388, 1523, 1547, 1589, 1632, 1672, 1696, 1784, 1824, 1864, 1904, 2081, 2368, 2370, 2398, 2400, 2428, 2430, 2458, 2485, 2487, 2512, 2514, 2539, 2541, 2566, 2568, 2590, 2612, 2684, 2705, 2753, 2946, 2983, 4623, 4918, 4921, 4938, 4950, 5340, 5411, 5426, 5508, 5614]
theorem objs_all : ((List.range len).all fun p => !objLine p || objLs.any (Nat.beq p)) = true := by decide +kernel
theorem obj0 : (((objLs.drop 0).take 12).all fun p => shutL (clearB 1024 205632) [] p) = true := by decide +kernel
theorem obj1 : (((objLs.drop 12).take 12).all fun p => shutL (clearB 1024 205632) [] p) = true := by decide +kernel
theorem obj2 : (((objLs.drop 24).take 12).all fun p => shutL (clearB 1024 205632) [] p) = true := by decide +kernel
theorem obj3 : (((objLs.drop 36).take 12).all fun p => shutL (clearB 1024 205632) [] p) = true := by decide +kernel
theorem obj4 : (((objLs.drop 48).take 12).all fun p => shutL (clearB 1024 205632) [] p) = true := by decide +kernel
theorem obj5 : (((objLs.drop 60).take 12).all fun p => shutL (clearB 1024 205632) [] p) = true := by decide +kernel
theorem obj6 : (((objLs.drop 72).take 12).all fun p => shutL (clearB 1024 205632) [] p) = true := by decide +kernel
theorem obj7 : (((objLs.drop 84).take 12).all fun p => shutL (clearB 1024 205632) [] p) = true := by decide +kernel
theorem obj_lines {p : Nat} (hp : p < len) : objLine p = false ∨ shutL (clearB 1024 205632) [] p = true := by
  have h := List.all_eq_true.1 objs_all p (List.mem_range.2 hp)
  rw [Bool.or_eq_true, Bool.not_eq_true'] at h
  refine h.imp_right fun h => ?_
  obtain ⟨q, h1, h2⟩ := List.any_eq_true.1 h
  rw [Nat.beq_eq] at h2; subst h2
  have split : ∀ x ∈ objLs, x ∈ objLs.take 12 ∨ x ∈ (objLs.drop 12).take 12 ∨ x ∈ (objLs.drop 24).take 12 ∨ x ∈ (objLs.drop 36).take 12 ∨ x ∈ (objLs.drop 48).take 12 ∨ x ∈ (objLs.drop 60).take 12 ∨ x ∈ (objLs.drop 72).take 12 ∨ x ∈ (objLs.drop 84).take 12 := by decide
  rcases split p h1 with h | h | h | h | h | h | h | h
  · exact List.all_eq_true.1 obj0 p h
  · exact List.all_eq_true.1 obj1 p h
  · exact List.all_eq_true.1 obj2 p h
  · exact List.all_eq_true.1 obj3 p h
  · exact List.all_eq_true.1 obj4 p h
  · exact List.all_eq_true.1 obj5 p h
  · exact List.all_eq_true.1 obj6 p h
  · exact List.all_eq_true.1 obj7 p h
end Lachesis.MegaMoe
