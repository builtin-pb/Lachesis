import Kernels.GatedDelta.HostBuffers
import Proofs.Kit.Input

/-! # State vectors and aliasing

Each v4.b64 load or store has four events. Each of them contributes
two adjacent words to a single row. A read and a store sharing even
one byte must be the same pair of words in the same task.
-/

namespace Lachesis.GatedDelta
open Front

theorem field_byte (x o : Nat) {i n : Nat} (hi : i < n) :
    (x.field o n) / 256 ^ i % 256 = x / 256 ^ (o+i) % 256 := by
  have hdiv : 256 ^ i * 256 ∣ 256 ^ n := by rw [← pow_succ]; exact Nat.pow_dvd_pow _ hi
  rw [Nat.field, ← Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ hdiv,
    Nat.mod_mul_right_div_self, Nat.div_div_eq_div_mul, pow_add]

theorem pair_bounds {k : KLaunch} {slot h e q : Nat} (hh : h < 32) (he : e < 128) (hq : q < 64) :
    state k slot ≤ stateAt k slot h e (2*q) ∧
    stateAt k slot h e (2*q) + 8 ≤ state k slot + 2097152 := by
  unfold stateAt; omega

namespace Setup
variable {k : KLaunch} {d : KDecoded} (s : Setup k d)
include s

theorem pair_gl {slot h e q : Nat} (hslot : slot < slots k) (hh : h < 32) (he : e < 128)
    (hq : q < 64) :
    bytesAt k (stateAt k slot h e (2*q)) 8 = some (gl k (stateAt k slot h e (2*q)) 8) :=
  (s.gl_get (s.state_buffer hslot) (pair_bounds hh he hq).1 (pair_bounds hh he hq).2).1

theorem state_elems (p : Thread k) {slot h e i : Nat}
    (hslot : slot < slots k) (hh : h < 32) (he : e < 128) (hi : i < 16) :
    (env k d p).elems (.sp .global) 8 4 (stateAt k slot h e (8*i)) =
      some ((List.range 4).map fun j => gl k (stateAt k slot h e (2*(4*i + j))) 8) := by
  have hw := s.state_bytes p hslot hh he hi
  obtain ⟨_, ha, -⟩ := Option.bind_eq_some_iff.1 hw
  rw [Env.elems, show (guard (_) : Option Unit) = some _ from ha, Option.bind_eq_bind, Option.bind_some]
  apply mapM_all
  intro j hj
  rw [List.mem_range] at hj
  rw [show stateAt k slot h e (8*i) + j*8 = stateAt k slot h e (2*(4*i+j)) by unfold stateAt; omega]
  simp only [s.global]
  exact s.pair_gl hslot hh he (by omega)

theorem pair_inj {b h e q b' h' e' q' : Nat}
    (hb : b < B k) (hh : h < 32) (he : e < 128) (hq : q < 64)
    (hb' : b' < B k) (hh' : h' < 32) (he' : e' < 128) (hq' : q' < 64)
    {l : Loc} (hl : l ∈ gl k (stateAt k (writeSlot k b) h e (2*q)) 8)
    (hl' : l ∈ gl k (stateAt k (writeSlot k b') h' e' (2*q')) 8) :
    b = b' ∧ h = h' ∧ e = e' ∧ q = q' := by
  obtain ⟨i,hi,hi'⟩ := mem_gl hl
  obtain ⟨j,hj,hj'⟩ := mem_gl hl'
  have h := KLaunch.allocLoc_inj hi' hj'
  have heq := s.state_inj (f := 2*q + i/4) (y := i%4) (f' := 2*q' + j/4) (y' := j%4)
    hb hh he (by omega) (by omega) hb' hh' he' (by omega) (by omega) (by unfold stateAt at h ⊢; omega)
  omega

/-- Aliasing resumes happen in place, and in this task alone. -/
theorem resume_overlap {b h e q b' h' e' q' : Nat}
    (hb : b < B k) (hh : h < 32) (he : e < 128) (hq : q < 64) (hr : readSlot k b ≠ 0xffffffff)
    (hb' : b' < B k) (hh' : h' < 32) (he' : e' < 128) (hq' : q' < 64)
    {l : Loc} (hl : l ∈ gl k (stateAt k (readSlot k b) h e (2*q)) 8)
    (hl' : l ∈ gl k (stateAt k (writeSlot k b') h' e' (2*q')) 8) :
    b = b' ∧ h = h' ∧ e = e' ∧ q = q' := by
  rw [(s.host.indices b hb).2.2.resolve_left hr] at hl
  exact s.pair_inj hb hh he hq hb' hh' he' hq' hl hl'

theorem pair_input {b h e q i j : Nat}
    (hb : b < B k) (hh : h < 32) (he : e < 128) (hq : q < 64)
    (hr : readSlot k b ≠ 0xffffffff) (hi : i < 2) (hj : j < 4)
    {l : Loc} (hl : (gl k (stateAt k (readSlot k b) h e (2*q)) 8)[4*i+j]? = some l) :
    k.init d l = .num (incoming k b h e (2*q+i) / 256 ^ j % 256) := by
  have hin := s.incoming_holds hb hr hh he (f := 2*q+i) (by omega)
  have hslot := (s.host.indices b hb).1
  rw [← (s.host.indices b hb).2.2.resolve_left hr] at hslot
  have hg := (s.gl_get (s.state_buffer hslot) (pair_bounds hh he hq).1 (pair_bounds hh he hq).2).2.2
  have ea := ((hg _ _).1 hl).2
  apply KLaunch.Holds.init s.admits hin hj
  rwa [show stateAt k (readSlot k b) h e (2*q+i) + j =
    stateAt k (readSlot k b) h e (2*q) + (4*i+j) by unfold stateAt; omega]

end Setup
end Lachesis.GatedDelta
