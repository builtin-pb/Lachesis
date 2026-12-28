import Kernels.FA4Backward.Pre.Addresses
import Kernels.FA4Backward.Strips

/-!
# The layout of the dQ clears

The launch indexes the packed query buffer in strides of one 64 KiB
tile per CTA. Each of the sixteen vector instructions clears a 4 KiB
strip. Its thread owns sixteen bytes as two eight-byte store elements.
These facts concern addresses alone and apply also to a prefix.
-/

namespace Lachesis.Backward.Pre
open Front Setup

set_option maxRecDepth 4096
set_option maxHeartbeats 600000

variable {S : Launches} {D : Setup S} {t u : S.Thread} {y : Cell}
  {j k r j' k' o : Nat}

theorem clear_offset (D : Setup S) (t : S.Thread) (j : Nat) :
    clear D t j =
      D.c.base (.accum .q) + 65536*block t + 4096*j + 16*tid t := by
  have stride : D.c.stride (.accum .q) = 16384*D.c.tiles := by
    have full := D.inv.sizes.full
    simp only [Call.stride,Call.padded,Call.tiles]
    omega
  have idx : linearIndex (D.c.tiles,D.c.packs,D.c.batch)
      (tile D t,pack D t,batch D t) = block t := linearIndex_pos _ _
  conv => rhs; rw [← idx]
  simp only [clear,Call.plane,Call.groups,stride,linearIndex]
  ring

/-- Read the indices from the byte offset in the allocation's dQ
buffer, even when the buffer begins partway through the allocation. -/
theorem Active.clear_decode (h : Active D t) (hj : j < 16) (hk : k < 2) (hr : r < 8)
    (eq : clear D t j + k*8 + r = D.c.base (.accum .q) + o) :
    block t = o/65536 ∧ j = o%65536/4096 ∧ tid t = o%4096/16 ∧
    k = o%16/8 ∧ r = o%8 := by
  have ht := h.bounds.1
  rw [clear_offset] at eq
  have a : o%65536 = 4096*j + 16*tid t + k*8 + r := by omega
  have b : o%4096 = 16*tid t + k*8 + r := by omega
  have c : o%16 = k*8 + r := by omega
  omega

theorem Active.clear_overlap (h : Active D t) (hu : Active D u)
    (hj : j < 16) (hk : k < 2) (hj' : j' < 16) (hk' : k' < 2)
    (meet : ¬Apart (clear D t j + k*8) 8 (clear D u j' + k'*8) 8) :
    t = u ∧ j = j' ∧ k = k' := by
  have ht := h.bounds.1
  have hv := hu.bounds.1
  rw [clear_offset,clear_offset] at meet
  unfold Apart at meet
  have cta : block t = block u := by omega
  have strip : j = j' := by omega
  have lane : tid t = tid u := by omega
  exact ⟨Setup.thread_ext (h.launch.trans hu.launch.symm) cta lane,strip,by omega⟩

/-- Use the same strip word as a main-kernel reduction. The two low
bits select an eight-byte store element and then one FP32 word. -/
theorem clear_cell (D : Setup S) (hy : y.Valid D.c) (hx : y.x = .q) :
    let w := Strips.queryWord y
    let j := 8*(y.i%32/16)+y.e%64/8
    let k := w%4/2
    j < 16 ∧ k < 2 ∧ ∃ t : S.Thread, Active D t ∧
      block t = linearIndex (D.c.tiles,D.c.packs,D.c.batch) (y.i/32,y.h/4,y.b) ∧
      tid t = w/4 ∧ accumulator D.c y = clear D t j + k*8 + w%2*4 := by
  intro w j k
  obtain ⟨hm,hr,hs,hw,_,_,addr⟩ := Layout.query_strip D.inv.sizes hy hx
  have hp : y.h/4 < D.c.packs := by
    have hh := hy.2.1
    simp only [hx,Call.channels,Call.packs] at hh ⊢
    omega
  change w < 1024 at hw
  let a := Buffer.accum .q
  change accumulator D.c y = D.c.base a + 4*(y.b*D.c.plane a + y.h/4*D.c.stride a +
    (16384*(y.i/32) + 8192*(y.i%32/16) + 1024*(y.e%64/8))) + 4*w at addr
  obtain ⟨t,⟨ht,idx,idt⟩,_⟩ := D.pre_thread hm hp hy.1 (by omega : w/4 < 256)
  obtain ⟨mt,pt,bt⟩ := xyz_coords t hm hp idx
  refine ⟨by unfold j; omega,by unfold k; omega,t,⟨ht⟩,idx,idt,?_⟩
  rw [addr]
  simp only [clear,batch,pack,tile,bt,pt,mt,idt,j,k,a]
  omega

end Lachesis.Backward.Pre

#print axioms Lachesis.Backward.Pre.Active.clear_decode
#print axioms Lachesis.Backward.Pre.Active.clear_overlap
#print axioms Lachesis.Backward.Pre.clear_cell
