import Kernels.AllReduce.Host
import Kernels.AllReduce.Region

/-! # Looking up an ordinary allocation through a global or generic address -/

namespace Lachesis.AllReduce
open Front

variable {C : Calls} {S : Launches}

namespace History
variable (H : History S C) (t : S.Thread)

theorem locate (w al p) : (S.prog.env t).locate w al p =
    (S.launches[t.1].ℓ.locate S.launches[t.1].d t.2.1 t.2.2 w al p).map (fun l => (some t.1.val, l)) := by
  obtain ⟨κ,c,u⟩ := t
  simp only [Launches.prog]
  split <;> rfl

include H

theorem group_bound (κ : Fin S.launches.length) :
    C.group (κ.val % 8) + 3*C.size < 2^64 := by
  have hm : S.launches[κ.val].multi = List.replicate 8 (C.group (κ.val % 8), 3*C.size) := (H.contract.call κ).multicast.1
  have ha := (H.accepts.2.1 _ (List.getElem_mem κ.isLt)).2.2.2.2.1
    (C.group (κ.val % 8), 3*C.size) (by rw [hm]; simp)
  exact ha.below ⟨_, _, fun _ => none⟩ (List.mem_append_right _ (List.mem_singleton_self _))

private theorem global_none (κ : Fin S.launches.length) (c u k p : Nat) :
    (S.launches[κ].d.vars S.launches[κ].ℓ.dyn).locate c u .global k p = none := by
  rw [KDecoded.vars_locate _ _ (by decide)]
  cases h : S.launches[κ].d.V.locate c u .global k p with
  | none => rfl
  | some l =>
    unfold Vars.locate at h
    obtain ⟨v,hv,_⟩ := List.exists_of_findSome?_eq_some h
    obtain ⟨hm,hs⟩ := List.mem_filter.mp hv
    exact ((H.accepts.2.1 _ (List.getElem_mem κ.isLt)).2.2.1 v hm (by simpa using hs)).elim

theorem at_heap {w : Win} (hw : w = .sp .global ∨ w = .generic)
    {a m b n : Nat} (g : Region S.launches[t.1] a m b n)
    {k o : Nat} (hk : 0 < k) (hal : (b+o) % k = 0) (he : o+k ≤ n) :
    (S.prog.env t).locate w k (b+o) = some (some t.1.val, .heap a o) := by
  obtain ⟨A,hA,e⟩ := Option.map_eq_some_iff.mp g.address
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
  have ha := H.admits t.1
  have loc := allocLoc_eq _ hA (Nat.le_add_right A.base o)
    (show A.base + o + k ≤ A.base + A.size by omega) hal hk
    (fun i B hi => ha.apart i a B A hi hA)
  rw [Nat.add_sub_cancel_left] at loc
  rw [locate]
  have hn := H.global_none t.1 t.2.1 t.2.2 k (A.base + o)
  rcases hw with rfl|rfl
  · simp only [KLaunch.locate, Vars.locateIn, hn, loc]; rfl
  · have win (s : Space) (x y : Nat)
        (h : genericWindow (PTX.vol S.launches[t.1].ℓ.cluster) s = some (x,y)) :
        ¬(x ≤ A.base+o ∧ A.base+o-x < y) := by
      have := ha.windows A (List.mem_of_getElem? hA) s x y h
      omega
    have hs := win .shared sharedGeneric (PTX.vol S.launches[t.1].ℓ.cluster * PTX.ctaSharedWindow) rfl
    have hl := win .local localGeneric slotSpace rfl
    simp only [KLaunch.locate, Vars.locateIn_generic, KLaunch.clusters, hs, hl, ↓reduceIte, hn, loc]
    rfl

theorem bytes_heap {w : Win} (hw : w = .sp .global ∨ w = .generic)
    {a m b n : Nat} (g : Region S.launches[t.1] a m b n)
    {k o : Nat} (hk : 0 < k) (hal : (b+o) % k = 0) (he : o+k ≤ n) :
    (S.prog.env t).bytes w k k (b+o) = some (heapBytes t.1.val a o k) := by
  simp only [Env.bytes, H.at_heap t hw g hk hal he, Option.isSome_some, guard,
    ↓reduceIte, Option.bind_eq_bind, Option.pure_def, Option.bind_some]
  apply mapM_some
  intro i hi
  rw [Nat.add_assoc]
  exact H.at_heap t hw g Nat.one_pos (Nat.mod_one _) (by have := List.mem_range.mp hi; omega)

theorem elems_heap {w : Win} (hw : w = .sp .global ∨ w = .generic)
    {a m b n : Nat} (g : Region S.launches[t.1] a m b n)
    {k u o : Nat} (hk : 0 < k*u) (hal : (b+o) % (k*u) = 0) (he : o+k*u ≤ n) :
    (S.prog.env t).elems w k u (b+o) = some (heapVec t.1.val a o k u) := by
  simp only [Env.elems, H.at_heap t hw g hk hal he, Option.isSome_some, guard,
    ↓reduceIte, Option.bind_eq_bind, Option.pure_def, Option.bind_some]
  refine mapM_some fun i hi => mapM_some fun j hj => ?_
  have h := Nat.mul_le_mul_right k (List.mem_range.mp hi)
  rw [Nat.succ_mul, Nat.mul_comm u] at h
  have := List.mem_range.mp hj
  rw [Nat.add_assoc b, Nat.add_assoc b]
  exact H.at_heap t hw g Nat.one_pos (Nat.mod_one _) (by omega)

/-- A rejected alignment check cannot redirect a guarded store to any other allocation. -/
theorem misaligned {k p : Nat} (h : p % k ≠ 0) :
    (S.prog.env t).locate (.sp .global) k p = none := by
  rw [locate]
  simp only [KLaunch.locate,Vars.locateIn,H.global_none t.1 t.2.1 t.2.2 k p,KLaunch.allocLoc,
    ite_eq_right h,Option.map_none]

end History
end Lachesis.AllReduce
