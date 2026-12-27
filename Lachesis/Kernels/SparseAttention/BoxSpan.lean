import Kernels.SparseAttention.BoxCover
import Kernels.SparseAttention.BoxQ

/-! # Head bytes across all strips

All 64 heads use the same coordinates, including any unwritten half of
the query. A transfer names each byte of its window exactly once.
-/

namespace Lachesis.SparseAttention.Box.Head
open Front

variable {k : KLaunch} {d : KDecoded} {r s i h e y : Nat} {a : Head} {q : Nat × Nat × Nat}

theorem span (hi : i < a.strips) (hq : q ∈ indices 64 a.width) :
    let f := a.col i + q.2.1
    a.col 0 ≤ f ∧ f < a.col 0 + a.width*a.strips ∧ f < 576 ∧
      (f-a.col 0)/a.width = i ∧ f%a.width = q.2.1 := by
  obtain ⟨-,he,-⟩ := mem_indices.mp hq
  rcases a with ⟨_ | _⟩ | _ <;> simp only [col,width,strips] at * <;> omega

theorem strip (k : KLaunch) (s r : Nat)
    (hh : h < 64) (he : a.col 0 ≤ e ∧ e < a.col 0 + a.width*a.strips) (hy : y < 2) :
    let i := (e-a.col 0)/a.width
    let q := (h,e%a.width,y)
    i < a.strips ∧ q ∈ indices 64 a.width ∧
    a.atShared s i q = Layout.kv s h e y ∧
    a.atGlobal k r i q = a.arr.addr k + 2*((a.stride/2)*(64*r+h)+e)+y := by
  dsimp only [atShared,atGlobal]
  rw [mem_indices]
  have hx : a.col ((e-a.col 0)/a.width) + e%a.width = e := by
    rcases a with ⟨_ | _⟩ | _ <;> simp only [col,width,strips] at * <;> omega
  rw [hx]
  refine ⟨?_,⟨hh,?_,hy⟩,rfl,?_⟩
  · rcases a with ⟨_ | _⟩ | _ <;> simp [col,width,strips] at * <;> omega
  · exact Nat.mod_lt _ (by rcases a with ⟨_ | _⟩ | _ <;> decide)
  · rcases a with ⟨_ | _⟩ | _ <;> simp [stride] <;> omega

theorem same_bank {s' i' : Nat} {q' : Nat × Nat × Nat}
    (hs : s < 3) (hi : i < a.strips) (hq : q ∈ indices 64 a.width)
    (hs' : s' < 3) (hi' : i' < a.strips) (hq' : q' ∈ indices 64 a.width)
    (eq : a.atShared s i q = a.atShared s' i' q') :
    i = i' ∧ q = q' ∧ (a.col i + q.2.1 < 512 → s = s') := by
  obtain ⟨-, -,he,ix,fx⟩ := span hi hq
  obtain ⟨-, -,he',ix',fx'⟩ := span hi' hq'
  obtain ⟨hh,-,hy⟩ := mem_indices.mp hq
  obtain ⟨hh',-,hy'⟩ := mem_indices.mp hq'
  obtain ⟨x,z,y,w⟩ := Layout.kv_inj hs hh he hy hs' hh' he' hy' eq
  rw [z] at ix fx
  exact ⟨ix.symm.trans ix',Prod.ext x (Prod.ext (fx.symm.trans fx') y),w⟩

theorem same_host {r' i' : Nat} {q' : Nat × Nat × Nat}
    (hi : i < a.strips) (hq : q ∈ indices 64 a.width)
    (hi' : i' < a.strips) (hq' : q' ∈ indices 64 a.width)
    (eq : a.atGlobal k r i q = a.atGlobal k r' i' q') :
    r = r' ∧ i = i' ∧ q = q' := by
  obtain ⟨hh,he,hy⟩ := mem_indices.mp hq
  obtain ⟨hh',he',hy'⟩ := mem_indices.mp hq'
  refine ⟨?_,?_,Prod.ext ?_ (Prod.ext ?_ ?_)⟩ <;>
    rcases a with ⟨_ | _⟩ | _ <;>
    simp only [atGlobal,col,width,strips,stride] at * <;> omega

theorem bank_nodup (c : Nat) (hs : s < 3) (hi : i < a.strips) :
    (a.bank c s i).Nodup := by
  refine List.Nodup.map_on (fun q hq q' hq' eq => ?_) (indices_nodup _ _)
  exact (same_bank hs hi hq hs hi hq' (Loc.byte.inj eq).2.2).2.1

theorem host_nodup (H : Setup k d) (t : Thread k) (hr : r < rows k) (hi : i < a.strips) :
    (a.host k r i).Nodup := by
  refine List.Nodup.map_on (fun q hq q' hq' eq => ?_) (indices_nodup _ _)
  have h := global H t hr hi hq
  have h' := global H t hr hi hq'
  rw [H.global,eq] at h
  rw [H.global] at h'
  exact (same_host hi hq hi hq' (Front.allocLoc_inj h h')).2.2

theorem paired (k : KLaunch) (r c s i : Nat) (hq : q ∈ indices 64 a.width) :
    ∃ z : Nat, (a.host k r i)[z]? = some (hostAt k (a.atGlobal k r i q)) ∧
      (a.bank c s i)[z]? = some (sm c (a.atShared s i q)) := by
  obtain ⟨z,hz⟩ := List.mem_iff_getElem?.mp hq
  exact ⟨z,by rw [host,List.getElem?_map,hz]; rfl,by rw [bank,List.getElem?_map,hz]; rfl⟩

end Lachesis.SparseAttention.Box.Head
