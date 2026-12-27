import Kernels.GatedDelta.HostBytes
import Kernels.GatedDelta.HostArith
import Kernels.GatedDelta.Spec

/-! # The writable regions and their owners

A slot can be padded out to any permitted pitch. Only the first 2097152 bytes belong to the state. First separate different slots, then compare offsets within one. The workspace uses four consecutive descriptors per CTA.
-/

namespace Lachesis.GatedDelta
open Front Flow

def work (k : KLaunch) (c j : Nat) := Arr.work.addr k + c * 512 + j * 128

theorem work_inj {k : KLaunch} {c c' j j' o o' : Nat}
    (hj : j < 4) (hj' : j' < 4) (ho : o < 128) (ho' : o' < 128)
    (eq : work k c j + o = work k c' j' + o') :
    c = c' ∧ j = j' ∧ o = o' := by
  unfold work at eq
  omega

theorem state_offset {k : KLaunch} {slot h e d : Nat} (hh : h < 32) (he : e < 128) (hd : d < 128) :
    state k slot ≤ stateAt k slot h e d ∧ stateAt k slot h e d + 4 ≤ state k slot + 2097152 := by
  unfold stateAt
  omega

namespace Setup
variable {k : KLaunch} {d : KDecoded} (s : Setup k d)
include s

theorem gl_apart {x y : Arr} (hx : x ∈ [Arr.out, .pool, .work]) (hne : x ≠ y)
    {a n b m : Nat} (ha : x.addr k ≤ a) (han : a+n ≤ x.addr k + x.size k)
    (hb : y.addr k ≤ b) (hbm : b+m ≤ y.addr k + y.size k)
    {l : Loc} (hla : l ∈ gl k a n) (hlb : l ∈ gl k b m) : False := by
  obtain ⟨i, hi, h1⟩ := mem_gl hla
  obtain ⟨j, hj, h2⟩ := mem_gl hlb
  have eq := KLaunch.allocLoc_inj h1 h2
  rcases s.host.apart x hx y hne with hh | hh <;> omega

theorem start_holds {b : Nat} (hb : b ≤ B k) :
    k.Holds (Arr.cu.addr k + 4*b) 4 (start k b) :=
  s.wordHolds (s.host.written .cu (by decide)) (by omega) (by rw [Arr.size]; omega)

theorem readSlot_holds {b : Nat} (hb : b < B k) :
    k.Holds (Arr.rd.addr k + 4*b) 4 (readSlot k b) :=
  s.wordHolds (s.host.written .rd (by decide)) (by omega) (by rw [Arr.size]; omega)

theorem writeSlot_holds {b : Nat} (hb : b < B k) :
    k.Holds (Arr.wr.addr k + 4*b) 4 (writeSlot k b) :=
  s.wordHolds (s.host.written .wr (by decide)) (by omega) (by rw [Arr.size]; omega)

theorem scalar_holds {x : Arr} {t h : Nat} (hx : x = .gate ∨ x = .beta)
    (ht : t < T k) (hh : h < 32) :
    k.Holds (x.addr k + 4 * (32 * t + h)) 4 (k.word (x.addr k + 4 * (32 * t + h))) := by
  rcases hx with rfl | rfl
  · exact s.wordHolds (s.host.written .gate (by decide)) (by omega) (by rw [Arr.size]; omega)
  · exact s.wordHolds (s.host.written .beta (by decide)) (by omega) (by rw [Arr.size]; omega)

theorem work_bounds {c j : Nat} (hc : c < k.nctas) (hj : j < 4) :
    Arr.work.addr k ≤ work k c j ∧ work k c j + 128 ≤ Arr.work.addr k + Arr.work.size k ∧
    work k c j % 128 = 0 := by
  have := s.nctas
  have ha : 128 ∣ Arr.work.addr k := s.host.aligned .work
  unfold work
  rw [Arr.size]
  omega

theorem work_bytes (t : Thread k) {j : Nat} (hj : j < 4) :
    (env k d t).bytes (.sp .global) 128 128 (work k t.1 j) = some (gl k (work k t.1 j) 128) := by
  obtain ⟨h, hn, ha⟩ := s.work_bounds t.1.isLt hj
  exact s.glBytes t (s.buffer .work) h hn (by decide) le_rfl ha

omit s in
theorem state_bounds {slot : Nat} (h : slot < slots k) :
    Arr.pool.addr k ≤ state k slot ∧ state k slot + 2097152 ≤ Arr.pool.addr k + Arr.pool.size k := by
  have := Nat.mul_le_mul_left (stride k) (show slot ≤ slots k - 1 by omega)
  rw [state, Nat.mul_assoc, Arr.size]
  omega

theorem state_apart {i j : Nat} (h : i < j) : state k i + 2097152 ≤ state k j := by
  have hp := Nat.mul_le_mul_left (stride k) h
  rw [Nat.mul_succ] at hp
  have := s.host.pitch.1
  simp only [state, Nat.mul_assoc]
  omega

theorem state_buffer {slot : Nat} (h : slot < slots k) : k.Buffer (state k slot) 2097152 :=
  KLaunch.Buffer.sub (s.buffer .pool) (state_bounds h).1 (state_bounds h).2

theorem state_bytes (t : Thread k) {slot h e i : Nat}
    (hslot : slot < slots k) (hh : h < 32) (he : e < 128) (hi : i < 16) :
    (env k d t).bytes (.sp .global) 32 32 (stateAt k slot h e (8*i)) =
      some (gl k (stateAt k slot h e (8*i)) 32) := by
  refine s.glBytes t (s.state_buffer hslot) ?_ ?_ (by decide) le_rfl ?_
  · unfold stateAt; omega
  · unfold stateAt; omega
  · have hb : 32 ∣ Arr.pool.addr k := s.host.aligned .pool
    have hd : 128 ∣ stride k * slot := dvd_mul_of_dvd_left s.host.pitch.2 _
    rw [stateAt, state, Nat.mul_assoc 4 (stride k)]
    omega

theorem incoming_holds {b h e f : Nat} (hb : b < B k) (hr : readSlot k b ≠ 0xffffffff)
    (hh : h < 32) (he : e < 128) (hf : f < 128) :
    k.Holds (stateAt k (readSlot k b) h e f) 4 (incoming k b h e f) := by
  rw [incoming, ite_eq_right (show readSlot k b ≠ 2 ^ 32 - 1 from hr)]
  exact s.wordHolds (s.host.resumed b hb hr) (state_offset hh he hf).1 (state_offset hh he hf).2

/-- A state byte at a selected slot belongs to just one prompt, head, row and coordinate. -/
theorem state_inj {b h e f y b' h' e' f' y' : Nat}
    (hb : b < B k) (hh : h < 32) (he : e < 128) (hf : f < 128) (hy : y < 4)
    (hb' : b' < B k) (hh' : h' < 32) (he' : e' < 128) (hf' : f' < 128) (hy' : y' < 4)
    (eq : stateAt k (writeSlot k b) h e f + y = stateAt k (writeSlot k b') h' e' f' + y') :
    b = b' ∧ h = h' ∧ e = e' ∧ f = f' ∧ y = y' := by
  unfold stateAt at eq
  have hes : writeSlot k b = writeSlot k b' := by
    rcases lt_trichotomy (writeSlot k b) (writeSlot k b') with lt | same | gt
    · have := s.state_apart lt; omega
    · exact same
    · have := s.state_apart gt; omega
  have heb : b = b' := by
    rcases lt_trichotomy b b' with lt | same | gt
    · exact (s.host.distinct b' hb' b lt hes.symm).elim
    · exact same
    · exact (s.host.distinct b hb b' gt hes).elim
  rw [hes] at eq
  omega

end Setup

/-- Even before identifying the loaded index, the predicate on a state store bounds its unsigned slot. -/
theorem slot_guard {k : KLaunch} {r a b p : Nat} (hr : r < 2 ^ 32)
    (e1 : a = AluOp.apply (.setp .lt 32 false) [r, slots k])
    (e2 : b = AluOp.apply (.setp .gt 32 true) [r, 4294967295])
    (e3 : p = AluOp.apply (.and 1) [b, a]) :
    p ≠ 0 ↔ r < 2 ^ 31 ∧ r < slots k := by
  rw [e3, e1, e2, a_ltu, a_gts, ind_and, ind_ne]
  have hs : slots k < 2 ^ 32 := Nat.mod_lt _ (by decide)
  unfold toInt
  split_ifs <;> omega

end Lachesis.GatedDelta
