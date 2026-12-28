import Kernels.FA4Backward.Main.Once
import Kernels.FA4Backward.Main.LoadReadPrivate
import Kernels.FA4Backward.Main.LoadReadOrder
import Kernels.FA4Backward.Main.LoadReadRecord
import Kernels.FA4Backward.Pre.SafeAux

/-! # Resolving a global byte touched in the main launch

First find its launch-local name. Only allocations map to the shared
host namespace. The only other possibility for global space would be a
module variable. The copies have none and instruction arguments are
parameter bytes. -/

namespace Lachesis.Backward.Main
open Front Setup Script Exec

variable {S : Launches} {t : S.Thread} {D : Setup S} {r : Record} {H : History S}
  {i k j : Nat} {l : Place} {e o : H.E} {y : Ev Place}
local notation "I" => ids S.Thread (Nat × Nat) (Nat × Nat) Place S.host
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

theorem local_space (H : History S) {x : Loc} (t : S.Thread)
    (ok : ∀ i j, x ≠ .heap i j) :
    H.X.space ((I).byte (some t.1.val,x)) = (job t).d.V.spaceOf x := by
  rw [Launches.byte_own ok,H.graph.space]
  change ((some t.1.val).bind (S.launches[·]?)).elim Space.global (·.d.V.spaceOf x) = _
  rw [Option.bind_some,List.getElem?_eq_getElem t.1.isLt]
  rfl

theorem global_loc (D : Setup S) (H : History S) (t : S.Thread) {x : Loc}
    (sp : H.X.space ((I).byte (some t.1.val,x)) = .global) :
    (∃ i j, x = .heap i j ∧ (I).byte (some t.1.val,x) = (none,x)) ∨
    ∃ name k, x = .byte name none k := by
  by_cases heap : ∃ i j, x = .heap i j
  · obtain ⟨i,j,rfl⟩ := heap
    have same : (S.launches[t.1.val]'t.1.isLt).memory = id := (D.inv.common _ (by rw [← D.ls]; exact List.getElem_mem t.1.isLt)).2.2.2.1
    exact .inl ⟨i,j,rfl,by rw [Launches.byte_heap (List.getElem?_eq_getElem t.1.isLt),same]; rfl⟩
  push Not at heap
  rw [local_space H t heap] at sp
  right
  cases x <;> try cases sp
  next name p k =>
    cases p with
    | none => exact ⟨name,k,rfl⟩
    | some p => obtain ⟨c,_|_⟩ := p <;> cases sp
  exact (heap _ _ rfl).elim

theorem internal_not_global (D : Setup S) (H : History S) (t : S.Thread) {x : Loc}
    (hi : internalLoc t (some t.1.val,x)) :
    H.X.space ((I).byte (some t.1.val,x)) ≠ .global := by
  intro sp
  rcases global_loc D H t sp with ⟨_,_,rfl,_⟩|⟨_,_,rfl⟩ <;> exact hi

theorem no_own_global (D : Setup S) (ok : H.Sound) (h : Active D t)
    (he : H.X.ev e = .own t (t,i) k y) (hy : ownAt H.runs t i k j = some y)
    (hi : H.X.In e l) : H.X.space l ≠ .global := by
  simp only [ownAt,Option.bind_eq_some_iff] at hy
  obtain ⟨r,hr,st,hs,hj⟩ := hy
  have hm := List.mem_of_getElem? hs
  have m := List.mem_of_getElem? hj
  obtain ⟨_,f⟩ := Reduction.classify h ok
  rcases f hr ⟨e,_,_,he⟩ with q|⟨_,_,oth,shape⟩|⟨_,_,_,_,s,shape⟩
  · exact (Auxiliary.quiet D q he (List.mem_flatten.mpr ⟨_,hm,m⟩) hi).not_global
  · rw [In,fp_own he] at hi
    obtain ⟨⟨tag,z⟩,mem,rfl⟩ := List.mem_map.mp hi
    obtain rfl := H.own_launch (List.mem_of_getElem? hr) hm m mem
    rcases oth.traffic h shape with yes|load
    · exact internal_not_global D H t ((yes.1 st hm y m).2 _ mem)
    rw [load.own] at hm
    obtain rfl := List.mem_singleton.mp hm
    obtain rfl := List.mem_singleton.mp m
    cases mem
  obtain ⟨_,_,_,_,_,rfl⟩ := s.resolve h shape
  obtain rfl := List.mem_singleton.mp hm
  obtain rfl := List.mem_singleton.mp m
  simp [In,fp_own he,Ev.fp] at hi

end Lachesis.Backward.Main
#print axioms Lachesis.Backward.Main.no_own_global
