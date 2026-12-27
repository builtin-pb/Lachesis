import Kernels.GatedDelta.Layout

namespace Lachesis.GatedDelta
open Front Flow
namespace Inverse

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem addrs {p n : Nat} (hp : p < 128) (even : n%2 = 0) : ∀ c ∈ block (p/64), ∀ u ∈ c.uses, u.part = .own c.pos → Own.addr p n c.pos = u.start n + off p c.pos := by
  have ad {pc a : Nat} (h : (match Code.at_ pc (part2 p 0 n ++ kept p 0 n ++ weighed p 0 n) with
    | some (.ld _ o _) | some (.st _ o _) | some (.ldm _ o _) | some (.stm _ o _) => o
    | _ => 0) = a) : Own.addr p n pc = a := by
    rw [← h,Own.addr,Own.op,Own.code,ite_eq_left hp]; rfl
  have go (v : Nat) {pc i j : Nat} {u : Use} (h : Own.addr p n pc = cell (inv n v) i j) (hu : u.start n = inv n v) (hs : off p pc = cell 0 i j) :
      Own.addr p n pc = u.start n + off p pc := by rw [h,cell_add (by unfold inv; omega),hu,hs]
  have go' (v : Nat) (hv : v < 2) {pc i j : Nat} (h : Own.addr p n pc = cell (wei v) i j) {b : Bool} (hs : off p pc = cell 0 i j) :
      Own.addr p n pc = Use.start { zone := .weights, j := v, part := .own pc, write := b } n + off p pc := by
    have : Use.start { zone := .weights, j := v, part := .own pc, write := b } n = wei v := by simp only [Use.start,Zone.base,Zone.size,Zone.depth,Zone.place,wei]; omega
    rw [h,cell_add (by unfold wei; omega),this,hs]
  unfold block blockA blockB blockC
  simp only [List.forall_mem_append]
  refine ⟨⟨?_,?_⟩,?_⟩
  all_goals
    repeat' first
      | exact List.forall_mem_nil _
      | refine List.forall_mem_cons.mpr ⟨?_,?_⟩
      | (intro hp
         first
           | exact go _ (ad rfl) rfl rfl
           | exact go' _ (by decide) (ad rfl) rfl
           | exact Part.noConfusion hp)

/-- What the lines move. -/
def shape (pc : Nat) : Move :=
  if pc ∈ [1423,1454] then .matrix false 1 else if pc ∈ [1427,1441,1458,1470] then .matrix true 1
  else if pc ∈ [1446,1475] then .matrix false 1 else if pc ∈ [1485,1526,1532,1517,1604,1610] then .matrix false 4
  else if pc ∈ [1489,1493,1536,1541,1542,1543,1569,1571,1572,1573] then .matrix true 4 else .words 4 4

def layout : Layout := ⟨off,shape⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem shapes {p n h : Nat} (hp : p < 128) : ∀ c ∈ block h, ∀ u ∈ c.uses, u.part = .own c.pos → ∃ o, Own.op p n c.pos = some o ∧ o.shape = shape c.pos ∧ o.shape.real = true := by
  have code : ∀ pc, Own.op p n pc = Code.at_ pc (part2 p 0 n ++ kept p 0 n ++ weighed p 0 n) := fun pc => by rw [Own.op,Own.code,ite_eq_left hp]
  unfold block blockA blockB blockC
  simp only [List.forall_mem_append]
  refine ⟨⟨?_,?_⟩,?_⟩
  all_goals
    repeat' first
      | exact List.forall_mem_nil _
      | refine List.forall_mem_cons.mpr ⟨?_,?_⟩
      | (intro hp
         first
           | exact ⟨_,(code _).trans rfl,rfl,rfl⟩
           | exact Part.noConfusion hp)

end Inverse
end Lachesis.GatedDelta
