import Kernels.MoeDispatch.History
import Kernels.AllReduce.CountMapping

/-! # The addresses of peer workspaces and private tensors

Before launch mapping, a heap byte has an allocation index. Afterwards its
memory number identifies it across the launches. The two coincide for each
of the eight workspaces.
-/

namespace Lachesis.Dispatch
open Front Exec

export AllReduce (Region heapBytes heapVec)
namespace heapBytes
export AllReduce.heapBytes (mapped address)
end heapBytes

theorem Calls.Valid.buffer_aligned {a : Calls} (h : a.Valid) {r : Nat} (hr : r < 8)
    (q : Nat) : 128 ∣ a.buffer r q :=
  (h.mapped r hr).1.add ((h.mapped r hr).2.mul_right _)

variable {C : Calls} {S : Launches}

namespace History
variable (H : History S C) {e : H.E}

theorem heap_own {κ : Fin S.launches.length} {a o n m t q k op}
    (he : H.X.ev e = .own t q k (.acc ⟨heapBytes κ.val a o n, op⟩))
    (hm : S.launches[κ].memory a = m) : H.X.fp e = globalBytes m o n := by
  rw [fp_own he]
  exact heapBytes.mapped hm

variable (κ : Fin S.launches.length)
include H

private theorem region {a m b sz : Nat}
    (hm : S.launches[κ].memory a = m)
    (eq : (S.launches[κ].ℓ.allocs[a]?).map (fun A => (A.base, A.size)) = some (b,sz)) :
    Region S.launches[κ] a m b sz := by
  refine ⟨eq, ?_, hm⟩
  obtain ⟨A,hA,e⟩ := Option.map_eq_some_iff.mp eq
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
  exact (H.admits κ).below A (List.mem_of_getElem? hA)

theorem buffers_at {q : Nat} (hq : q < 8) :
    Region S.launches[κ] q q (C.buffer (κ.val%8) q) (At.size C.capacity) := by
  apply H.region
  · rw [H.contract.call]
    simp only [Calls.run, Calls.memory, ite_eq_left hq]
  · rw [H.contract.call]
    simp only [Calls.run, Calls.allocations, List.getElem?_map, List.getElem?_zipIdx]
    rw [List.getElem?_append_left (by simpa using hq), List.getElem?_map, List.getElem?_range hq]
    rfl

theorem tensor_at {i p : Nat}
    (hp : (C.tensors (κ.val/48) (κ.val%8) (κ.val/8%6))[i]? = some p) :
    Region S.launches[κ] (8+i) (localMem (κ.val/48) (κ.val%8) p)
      (C.tensor (κ.val/48) (κ.val%8) p) (C.tensorSize (κ.val/48) (κ.val%8) p) := by
  apply H.region
  · rw [H.contract.call]
    simp only [Calls.run, Calls.memory, ite_eq_right (by omega : ¬ 8+i < 8),
      Nat.add_sub_cancel_left, List.getD_eq_getElem?_getD, hp, Option.getD_some]
  · rw [H.contract.call]
    simp only [Calls.run, Calls.allocations, List.getElem?_map, List.getElem?_zipIdx]
    rw [List.getElem?_append_right (by simp), List.length_map, List.length_range,
      Nat.add_sub_cancel_left, List.getElem?_map, hp]
    rfl

variable (t : S.Thread)
omit H in
theorem locate (w al p) : (S.prog.env t).locate w al p =
    (S.launches[t.1].ℓ.locate S.launches[t.1].d t.2.1 t.2.2 w al p).map (fun l => (some t.1.val, l)) := by
  obtain ⟨κ,c,u⟩ := t
  simp only [Launches.prog]
  split <;> rfl

theorem global_none (κ : Fin S.launches.length) (c u k p : Nat) :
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

end History
end Lachesis.Dispatch
