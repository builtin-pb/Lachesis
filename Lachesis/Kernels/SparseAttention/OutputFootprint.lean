import Kernels.SparseAttention.OutputCover

/-! # Physical locations of the output tiles -/

namespace Lachesis.SparseAttention.Output
open Front Box

variable {k : KLaunch} {d : KDecoded} {r r' h e y w w' j j' : Nat} {l : Loc}

theorem allocated (H : Setup k d) (hr : r < rows k) (hh : h < 64) (he : e < 512) (hy : y < 2) :
    k.allocLoc 1 (Arr.out.addr k + 2*(512*(64*r+h)+e)+y) =
      some (hostAt k (Arr.out.addr k + 2*(512*(64*r+h)+e)+y)) := by
  exact Box.buffer H (H.host.buffers .out) (by simp only [Arr.size]; omega)

/-- Every byte of a TMA output write is in the host output buffer. -/
theorem inside (H : Setup k d) (hr : r < rows k) (hw : w < 2) (hj : j < 4)
    (hl : l ∈ Head.out.host k r (strip w j)) :
    ∃ z < Arr.out.size k, k.allocLoc 1 (Arr.out.addr k + z) = some l := by
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hl
  obtain ⟨hh,hx,hy⟩ := mem_indices.mp hp
  have hs := strip_lt hw hj
  change p.2.1 < 64 at hx
  refine ⟨1024*(64*r+p.1)+2*(64*strip w j+p.2.1)+p.2.2,by simp only [Arr.size]; omega,?_⟩
  rw [← Nat.add_assoc,← Nat.add_assoc]
  exact Box.buffer H (H.host.buffers .out) (by simp only [Arr.size]; omega)

/-- The physical location of a byte identifies the row, sender and batch.
In particular two different senders or batches cannot both write it. -/
theorem same_writer (H : Setup k d) (t : Thread k)
    (hr : r < rows k) (hw : w < 2) (hj : j < 4)
    (hr' : r' < rows k) (hw' : w' < 2) (hj' : j' < 4)
    (hl : l ∈ Head.out.host k r (strip w j)) (hl' : l ∈ Head.out.host k r' (strip w' j')) :
    r = r' ∧ w = w' ∧ j = j' := by
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hl
  obtain ⟨q,hq,eq⟩ := List.mem_map.mp hl'
  have a := Head.global (a := .out) H t hr (strip_lt hw hj) hp
  have b := Head.global (a := .out) H t hr' (strip_lt hw' hj') hq
  rw [H.global] at a
  rw [H.global,eq] at b
  obtain ⟨rfl,h,_⟩ := Head.same_host (a := .out) (strip_lt hw hj) hp (strip_lt hw' hj') hq
    (Front.allocLoc_inj a b)
  unfold strip at h
  omega

theorem host_index (k : KLaunch) (r : Nat) (hw : w < 2) (hj : j < 4)
    (hh : h < 64) (he : e < 512) (hy : y < 2) (owns : strip w j = e/64) :
    ∃ i : Nat, (Head.out.host k r (strip w j))[i]? =
      some (hostAt k (Arr.out.addr k + 2*(512*(64*r+h)+e)+y)) ∧
      (indices 64 64)[i]? = some (h,e%64,y) := by
  have pm : (h,e%64,y) ∈ indices 64 64 :=
    mem_indices.mpr ⟨hh,Nat.mod_lt _ (by decide),hy⟩
  obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp pm
  obtain ⟨wi,ji⟩ := (strip_eq hw).mp owns
  have ha := (host_eq (k := k) (r := r) (r' := r) hw hj pm hh he hy).mpr ⟨rfl,wi,ji,rfl⟩
  refine ⟨i,?_,hi⟩
  rw [Head.host,List.getElem?_map,show Head.out.width = 64 from rfl,hi,Option.map_some]
  exact congrArg some (congrArg (hostAt k) ha)

end Lachesis.SparseAttention.Output
