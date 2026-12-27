import Kernels.SparseAttention.OutputPlan
import Kernels.SparseAttention.BoxSpan

/-! # Output byte ownership
The producing thread and the sending warp are different coordinates.
An entire TMA strip belongs to one sender. Its source consists of
eight writes by each of the 64 threads in the selected half.
-/

namespace Lachesis.SparseAttention.Output
open Front Box

variable {k : KLaunch} {s t h e y l j v z w r r' : Nat}

theorem strip_eq (hw : w < 2) :
    strip w j = e/64 ↔ w = e/128%2 ∧ j = 2*(e/256)+e/64%2 := by
  unfold strip; omega

theorem chunk_eq (hs : s < 3) (ht : t < 3) (hl : l < 128) (hj : j < 4)
    (hv : v < 8) (hz : z < 16) (hh : h < 64) (he : e < 512) (hy : y < 2) :
    dest s l j v + z = Layout.kv t h e y ↔
      s = t ∧ l = 64*(e/128%2)+h ∧ j = 2*(e/256)+e/64%2 ∧
        v = e%64/8 ∧ z = 2*(e%8)+y := by
  have ha := byte_at (s := s) (x := z/2) (y := z%2) hl hj hv (by omega) (by omega)
  rw [Nat.div_add_mod] at ha
  rw [ha]
  have lo : l/64 < 2 := by omega
  have u := strip_lt lo hj
  constructor
  · intro eq
    obtain ⟨h₁,h₂,h₃,h₄⟩ := Layout.kv_inj hs (by omega) (by omega) (by omega)
      ht hh (by omega) hy eq
    have ts := (strip_eq (j := j) (e := e) lo).mp (by omega)
    exact ⟨h₄ (by omega),by omega,ts.2,by omega,by omega⟩
  · rintro ⟨rfl,h₁,h₂,h₃,h₄⟩
    have ts := (strip_eq (j := j) (e := e) lo).mpr ⟨by omega,h₂⟩
    congr 1 <;> omega

theorem host_eq {p : Nat × Nat × Nat} (hw : w < 2) (hj : j < 4)
    (hp : p ∈ indices 64 64) (hh : h < 64) (he : e < 512) (hy : y < 2) :
    Head.out.atGlobal k r (strip w j) p = Arr.out.addr k + 2*(512*(64*r'+h)+e)+y ↔
      r = r' ∧ w = e/128%2 ∧ j = 2*(e/256)+e/64%2 ∧ p = (h,e%64,y) := by
  obtain ⟨hi,hq,_,ha⟩ := Head.strip (a := .out) (e := e) k 0 r' hh ⟨Nat.zero_le _,he⟩ hy
  change e/64 < Head.out.strips at hi
  change (h,e%64,y) ∈ indices 64 64 at hq
  change Head.out.atGlobal k r' (e/64) (h,e%64,y) = Arr.out.addr k + 2*(512*(64*r'+h)+e)+y at ha
  rw [← ha]
  constructor
  · intro eq
    obtain ⟨rfl,hi',rfl⟩ := Head.same_host (a := .out) (strip_lt hw hj) hp hi hq eq
    exact ⟨rfl,((strip_eq (j := j) (e := e) hw).mp hi').1,((strip_eq (j := j) (e := e) hw).mp hi').2,rfl⟩
  · rintro ⟨rfl,wo,jo,rfl⟩
    rw [(strip_eq (j := j) (e := e) hw).mpr ⟨wo,jo⟩]

end Lachesis.SparseAttention.Output
