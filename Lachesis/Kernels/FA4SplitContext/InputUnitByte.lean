import Kernels.FA4SplitContext.InputUnitTransfer

/-! # Forward copy reads have in-bounds allocation names
Only active coordinates contribute to the source footprint. In
particular a padded destination never entails a source read. -/
namespace Lachesis.FA4SplitContext.Tile.Input.Async
open Front Flow Prepare Exec
open Dispatch (Location)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {t : S.Thread} {z e : H.E} {l : Location}
  {b : Access Location H.E .unit} {x : Buffer} {j : Nat}

private theorem allocation (H : History c S p f a) (hj : j<c.bytes x) :
    AtByte f.ℓ (c.base x+j)
      ((ids S.Thread (Nat × Nat) (Nat × Nat) Location S.host).byte
        (some 1,arrayLoc c p.ℓ x j)) := by
  have names := H.heap_names (i:=1) (by simp [H.launches]) (ls:=[arrayLoc c p.ℓ x j])
    (fun _ h => bytesAt.heap (H.bytes x (off:=j) (n:=1) hj) (by
      rw [List.mem_singleton] at h
      rw [h]
      exact .head _))
  refine ⟨_,?_,(List.cons.inj names).1⟩
  simpa only [KLaunch.allocLoc,H.contract.same.1] using H.array_loc x j hj

theorem Source.byte (src : Source c p t.2.1.val b)
    (ht : t.1.val=1) (ev : H.X.ev e=.unit z b) (hit : H.X.In e l) :
    (∃ x ∈ [Buffer.q,.k,.v], ∃ j<c.bytes x, AtByte f.ℓ (c.base x+j) l) ∨
    ∃ j<c.bytes .maps, AtByte f.ℓ (c.base .maps+j) l := by
  rw [In,fp_unit ev] at hit
  obtain ⟨_,mem,rfl⟩ := List.mem_map.mp hit
  cases src with
  | @data x n col row h off v box =>
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp mem
    obtain ⟨list,inside⟩ := List.mem_filter.mp hi
    obtain ⟨_,he,hy⟩ := Strip.mem.mp list
    obtain ⟨lo,high⟩ := box.bounds (i:=i) he hy (of_decide_eq_true inside)
    have small : Strip.src c x col row h i - c.base x < c.bytes x := by omega
    exact .inl ⟨x,by simpa using box.kind,_,small,allocation H small⟩
  | descriptor =>
    obtain ⟨_,raw,rfl⟩ := List.mem_map.mp mem
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp raw
    have := List.mem_range.mp hj
    have := (map_slot H ht).1
    have small : 128*t.2.1.val+0+j<c.bytes .maps := by
      change _ < 128*c.slots
      omega
    exact .inr ⟨_,small,allocation H small⟩

end Lachesis.FA4SplitContext.Tile.Input.Async
#print axioms Lachesis.FA4SplitContext.Tile.Input.Async.Source.byte
