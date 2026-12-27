import Kernels.AllReduce.Address
import Kernels.AllReduce.Param

/-! # The multicast store

All eight lookups succeed. Each has four elements, with the element index restarting at zero in every memory. The store's event number, in contrast, runs from 0 through 31. -/

namespace Lachesis.AllReduce
open Front

abbrev Byte := Option Nat × Loc

def copies (κ o : Nat) : List (List Byte × Nat) :=
  (List.range 8).flatMap fun q => (heapVec κ (14+q) o 4 4).zipIdx

theorem copies_length (κ o : Nat) : (copies κ o).length = 32 := by rfl

theorem copy_at (κ o : Nat) {q i : Nat} (hq : q < 8) (hi : i < 4) :
    (copies κ o)[4*q+i]? = some (heapBytes κ (14+q) (o+i*4) 4, i) := by
  interval_cases q <;> interval_cases i <;> rfl

private theorem filtered {α β : Type} {f : α → Option β} {g : α → β} {l : List α}
    (h : ∀ a ∈ l, f a = some (g a)) : l.filterMap f = l.map g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.filterMap_cons, h a (by simp), ih (fun a ha => h a (by simp [ha]))]
    rfl

private def member (κ b n q al p : Nat) : Option Byte :=
  if p % al = 0 ∧ b ≤ p ∧ p < b+n then some (some κ, .heap (14+q) (p-b)) else none

private theorem member_vec (e : Env Reg Byte) (κ b n q o : Nat)
    (ha : (b+o) % 16 = 0) (he : o+16 ≤ n) :
    ({e with locate := fun _ => member κ b n q} : Env Reg Byte).elems
      (.sp .global) 4 4 (b+o) = some (heapVec κ (14+q) o 4 4) := by
  have hd : member κ b n q 16 (b+o) = some (some κ, .heap (14+q) o) := by
    simp [member, ha, show o < n by omega]
  simp only [Env.elems, show (4:Nat)*4 = 16 from rfl, hd, Option.isSome_some, guard,
    ↓reduceIte, Option.bind_eq_bind, Option.pure_def, Option.bind_some]
  refine mapM_some fun i hi => mapM_some fun j hj => ?_
  have := List.mem_range.mp hi
  have := List.mem_range.mp hj
  rw [Nat.add_assoc b, Nat.add_assoc b]
  simp [member, Nat.mod_one, show o+i*4+j < n by omega]

namespace History
variable {S : Launches} {C : Calls} (H : History S C) (t : S.Thread)
include H

private theorem views : (S.prog.env t).multi =
    (List.range 8).map (member t.1.val (C.group (t.1.val % 8)) (3*C.size)) := by
  have group := H.contract.call t.1
  rw [multi, group.length, group.multicast.1]
  rfl

theorem no_view {o : Nat} (ha : o % 16 ≠ 0) :
    let e := S.prog.env t
    let p := C.group (t.1.val % 8) + o
    (e.multi.filterMap fun f => ({e with locate := fun _ => f} : Env Reg Byte).elems
      (.sp .global) 4 4 p).flatMap (·.zipIdx) = [] := by
  have al : (C.group (t.1.val % 8) + o) % 16 ≠ 0 := by
    rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd (H.contract.aligned.2.1 _),Nat.zero_add,Nat.mod_mod]
    exact ha
  dsimp only
  rw [H.views t,List.filterMap_map,List.filterMap_eq_nil_iff.mpr]
  · rfl
  intro q _
  have none : member t.1.val (C.group (t.1.val % 8)) (3*C.size) q (4*4)
      (C.group (t.1.val % 8)+o) = none := by
    unfold member
    exact ite_eq_right (fun h => al h.1)
  simp only [Function.comp_apply,Env.elems,none]
  rfl

theorem multicast {o : Nat} (ha : o % 16 = 0) (he : o+16 ≤ 3*C.size) :
    let e := S.prog.env t
    let p := C.group (t.1.val % 8) + o
    (e.multi.filterMap fun f => ({e with locate := fun _ => f} : Env Reg Byte).elems
      (.sp .global) 4 4 p).flatMap (·.zipIdx) = copies t.1.val o := by
  have al : (C.group (t.1.val % 8) + o) % 16 = 0 := by
    rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd (H.contract.aligned.2.1 _), ha]
  dsimp only
  rw [H.views t, List.filterMap_map]
  trans ((List.range 8).map (fun q => heapVec t.1.val (14+q) o 4 4)).flatMap (·.zipIdx)
  · apply congrArg (fun l : List (List (List Byte)) => l.flatMap (·.zipIdx))
    apply filtered
    intro q _
    exact member_vec (S.prog.env t) _ _ _ q o al he
  · rw [List.flatMap_map]
    rfl

end History
end Lachesis.AllReduce
#print axioms Lachesis.AllReduce.History.multicast
