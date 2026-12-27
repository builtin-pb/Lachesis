import Kernels.AllReduce.Host
import Kernels.AllReduce.Region
import Kernels.AllReduce.Ring.Bytes

/-! # The two names of an allocation

The footprint uses the memory number for either address. The address uses the base of the allocation, or the base of its multicast mapping. Unlike the single-address case, the two bases need not agree. -/

namespace Lachesis.AllReduce
open Front Exec

variable {S : Launches} {C : Calls} {κ : Fin S.launches.length} {a o n m b sz : Nat}

namespace heapBytes

theorem mapped {Th Cta : Type} [Inhabited Cta] (hm : S.launches[κ].memory a = m) :
    (heapBytes κ.val a o n).map (ids Th Cta (Nat × Nat) (Option Nat × Loc) S.host).byte =
      globalBytes m o n := by
  simp only [heapBytes, globalBytes, List.map_map]
  apply List.map_congr_left
  intro i _
  exact (Launches.byte_heap (List.getElem?_eq_getElem κ.isLt)).trans (congrArg (fun u => (none, Loc.heap u (o+i))) hm)

private theorem addr (hn : 0 < n) : S.host.address (heapBytes κ.val a o n) =
    some ((S.launches[κ].ℓ.allocs[a]?).elim
      ((S.launches[κ].multi[a - S.launches[κ].ℓ.allocs.length]?).elim 0 (·.1)) (·.base)) := by
  have head : (heapBytes κ.val a o n).head? = some (some κ.val, Loc.heap a o) := by
    simp [List.head?_eq_getElem?, heapBytes, List.getElem?_range hn]
  simp [HostProgram.address, head, Launches.host]

theorem address (h : Region S.launches[κ] a m b sz) (hn : 0 < n) :
    S.host.address (heapBytes κ.val a o n) = some b := by
  obtain ⟨A,ha,eq⟩ := Option.map_eq_some_iff.mp h.address
  rw [addr hn, ha]
  exact congrArg some (Prod.mk.inj eq).1

theorem multicast {k j r u q : Nat} (h : Launch C k j r u S.launches[κ])
    (hq : q < 8) (hn : 0 < n) :
    S.host.address (heapBytes κ.val (14+q) o n) = some (C.group r) := by
  rw [addr hn, List.getElem?_eq_none (by rw [h.length]; omega), h.length, h.multicast.1]
  rw [Nat.add_sub_cancel_left, List.getElem?_replicate, ite_eq_left hq]
  rfl

end heapBytes

namespace History
variable (H : History S C) {e : H.E}

theorem heap_own {t q k op} (he : H.X.ev e = .own t q k (.acc ⟨heapBytes κ.val a o n, op⟩))
    (hm : S.launches[κ].memory a = m) : H.X.fp e = globalBytes m o n := by
  rw [fp_own he]
  exact heapBytes.mapped hm

theorem heap_unit {i op} (he : H.X.ev e = .unit i ⟨heapBytes κ.val a o n, op⟩)
    (hm : S.launches[κ].memory a = m) : H.X.fp e = globalBytes m o n := by
  rw [fp_unit he]
  exact heapBytes.mapped hm

end History
end Lachesis.AllReduce
