import Kernels.FA4Backward.Main.ComputeValueTransfers

/-! # Which rows and columns a paired product can touch -/

namespace Lachesis.Backward.Main.Tensor
open Front Setup Exec

set_option maxHeartbeats 1400000
set_option maxRecDepth 12000

variable {S : Launches} {D : Setup S} {t : S.Thread} {H : History S} {e : H.E}
  {c r d j h a b i q : Nat} {p : Product t} {fp : List Place} {l : Place}
  {g : Nat → Nat → Nat → Nat} {op : AsyncOperand} {x : Mma} {acc : Bool}

theorem destination (lay : PairedLayout x)
    (hit : (some 1,.cell c r d) ∈ outFp t j x) :
    block t+j = c ∧ r < 128 ∧ x.d ≤ d ∧ d < x.d + (if x.m = 128 then 64 else 128) := by
  rw [outFp,lay.cells] at hit
  obtain ⟨z,hz,eq⟩ := List.mem_map.mp hit
  obtain ⟨a,ha,hm⟩ := List.mem_flatMap.mp hz
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hm
  have ra := List.mem_range.mp ha
  have rb := List.mem_range.mp hb
  have rhs := Loc.cell.inj (Prod.mk.inj eq).2
  refine ⟨rhs.1,?_,?_,?_⟩
  · rw [← rhs.2.1]
    exact (lay.inside ra rb).1
  · rw [← rhs.2.2]
    exact Nat.le_add_right _ _
  rw [← rhs.2.2]
  rcases lay.form with ⟨hm,_⟩|⟨hm,_⟩
  · simp only [lay.narrow hm,hm,↓reduceIte]; omega
  simp only [lay.wide hm,hm,show (256:Nat) ≠ 128 by decide,↓reduceIte]; omega

theorem dest_cells (ht : Active D t) (l : Place) (hit : l ∈ outFp t j x) : CellPlace l := by
  obtain ⟨r,d,_,rfl⟩ := Product.out_cell hit
  exact ⟨block t+j,r,d,by rw [ht.launch]⟩

theorem shared_off : (some 1,.cell c r d) ∉ sharedFp t j h g := by
  intro hit
  obtain ⟨_,_,hm⟩ := List.mem_flatMap.mp hit
  obtain ⟨_,_,hp⟩ := List.mem_flatMap.mp hm
  obtain ⟨_,_,eq⟩ := List.mem_map.mp hp
  simp [FA4Causal.sm_eq] at eq

theorem packed_cells (ht : Active D t) (l : Place) (hit : l ∈ packedFp t j a) : CellPlace l := by
  obtain ⟨_,h,rfl⟩ := List.mem_map.mp hit
  obtain ⟨r,_,z,_,rfl⟩ := mem_rectangle.mp h
  exact ⟨block t+j,r,a+z,by rw [ht.launch]⟩

theorem packed_loc (hit : (some 1,.cell c r d) ∈ packedFp t j a) :
    block t+j = c ∧ r < 128 ∧ a ≤ d ∧ d < a+8 := by
  obtain ⟨_,h,eq⟩ := List.mem_map.mp hit
  obtain ⟨r',hr,z,hz,rfl⟩ := mem_rectangle.mp h
  have rhs := Loc.cell.inj (Prod.mk.inj eq).2
  exact ⟨rhs.1,rhs.2.1 ▸ hr,by omega,by omega⟩

def Packed (p : Product t) (slot : Option Nat) : Prop :=
  ∀ {j fp op}, (fp,op) ∈ p.inputs j →
    ∀ {c r d}, (some 1,.cell c r d) ∈ fp →
      (p.x.accumulate = true ∧ fp = outFp t j p.x ∧ op = .acc) ∨
      ∃ a, slot = some a ∧ fp = packedFp t j a ∧ op = .tmem

private theorem packed {slot : Option Nat}
    (rows : ∀ {j c r d}, (some 1,.cell c r d) ∈ p.rows j →
      ∃ a, slot = some a ∧ p.rows j = packedFp t j a ∧ p.x.aTmem = true)
    (cols : ∀ {j c r d}, (some 1,.cell c r d) ∉ p.cols j) : Packed p slot := by
  intro j fp op src c r d h
  simp only [Product.inputs,List.mem_cons] at src
  rcases src with left|right|right|carry
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj left
    obtain ⟨a,eq,pack,on'⟩ := rows h
    exact .inr ⟨a,eq,pack,ite_eq_left on'⟩
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj right
    exact (cols h).elim
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj right
    exact (cols h).elim
  split at carry
  · exact .inl ⟨by assumption,Prod.mk.inj (List.mem_singleton.mp carry)⟩
  cases carry

theorem packed_score : Packed (.score t a b d i) none :=
  packed (fun h => (shared_off h).elim) shared_off

theorem packed_query : Packed (.dq t q i acc) none :=
  packed (fun h => (shared_off h).elim) shared_off

theorem packed_kv : Packed (.kv t a b i acc) (some (a+8*i)) :=
  packed (fun _ => ⟨_,rfl,rfl,rfl⟩) shared_off

end Lachesis.Backward.Main.Tensor
#print axioms Lachesis.Backward.Main.Tensor.destination
#print axioms Lachesis.Backward.Main.Tensor.packed_kv
