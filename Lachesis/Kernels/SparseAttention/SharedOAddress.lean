import Kernels.SparseAttention.OutputLayout
import Kernels.SparseAttention.BoxQ
import Kernels.SparseAttention.MemoryRegion

/-! # The batch and writer of an output byte -/

namespace Lachesis.SparseAttention.Memory
open Front

variable {k : KLaunch} {t : Thread k} {a a' b b' h h' c v z s s' : Nat}

/-- A batch corresponds to a single strip for each of the two senders. -/
def OutByte (s z b a h v : Nat) :=
  b < 2 ∧ a < 4 ∧ h < 64 ∧ v < 8 ∧ ∃ l < 8, ∃ y < 2,
    z = Layout.kv s h (64*Output.strip b a+8*v+l) y

theorem OutByte.bounds (p : OutByte s z b a h v) :
    z / 65536 = s ∧ z < 65536*(s+1) := by
  obtain ⟨hb,ha,hh,hv,l,hl,_,hy,rfl⟩ := p
  have := Output.strip_lt hb ha
  have hr := Layout.main_range (s := s) hh
    (e := 64*Output.strip b a+8*v+l) (by omega) hy
  omega

theorem OutByte.same {v' : Nat} (hs : s < 3) (hs' : s' < 3)
    (p : OutByte s z b a h v) (q : OutByte s' z b' a' h' v') :
    b = b' ∧ a = a' ∧ h = h' ∧ v = v' := by
  obtain ⟨hb,ha,hh,hv,l,hl,_,hy,rfl⟩ := p
  obtain ⟨hb',ha',hh',hv',l',hl',_,hy',eq⟩ := q
  have lt := Output.strip_lt hb ha
  have lt' := Output.strip_lt hb' ha'
  obtain ⟨head,col,_⟩ := Layout.kv_inj hs hh (by omega) hy hs' hh' (by omega) hy' eq
  unfold Output.strip at col
  omega

theorem chunk_byte (hw : wp t < 4) (ha : a < 4) (hv : v < 8)
    (hit : sm c z ∈ smBytesAt t.1 (Output.dest s t.2 a v) 16) :
    OutByte s z (t.2.val/64) a (t.2.val%64) v := by
  obtain ⟨n,hn,eq⟩ := List.mem_map.mp hit
  have := List.mem_range.mp hn
  unfold wp at hw
  refine ⟨by omega,ha,by omega,hv,n/2,by omega,n%2,by omega,?_⟩
  exact (sm_eq eq).2.symm.trans (by
    convert Output.byte_at (s := s) (l := t.2.val) (by omega) ha hv
      (x := n/2) (by omega) (y := n%2) (by omega) using 1
    omega)

theorem send_byte (hw : b < 2) (ha : a < 4)
    (hit : sm c z ∈ Box.Head.out.bank h s (Output.strip b a)) :
    ∃ h' v, OutByte s z b a h' v := by
  obtain ⟨⟨j,e,y⟩,hp,eq⟩ := List.mem_map.mp hit
  obtain ⟨hj,he,hy⟩ := Box.mem_indices.mp hp
  change e < 64 at he
  refine ⟨j,e/8,hw,ha,hj,by omega,e%8,by omega,y,hy,?_⟩
  rw [show 64*Output.strip b a+8*(e/8)+e%8 = 64*Output.strip b a+e by omega]
  exact (sm_eq eq).2.symm

end Lachesis.SparseAttention.Memory
#print axioms Lachesis.SparseAttention.Memory.send_byte
