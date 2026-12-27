import Kernels.SparseAttention.Layout
import Proofs.Kit.Flow.Arith

/-! # The output vectors

For a thread numbered l the head is l % 64, and l / 64 selects one
half of the output. Batch j takes columns 64*j .. 64*j+63 of that
thread's Tensor Memory row. Each vector is one 16-byte swizzle atom.
-/

namespace Lachesis.SparseAttention.Output
open Front Flow

variable {l s j v x y : Nat}

def strip (b j : Nat) := 2*b+j%2+4*(j/2)
def offset (s l v : Nat) := 65536*s+128*(l%64)+16*v
def delta (j : Nat) := 8192*(j%2)+32768*(j/2)

def dest (s l j v : Nat) :=
  Layout.sw 128 (offset s l v) + 16384*(l/64) + delta j

theorem strip_lt {b : Nat} (hb : b < 2) (hj : j < 4) : strip b j < 8 := by
  unfold strip; omega

theorem offset_ok (hs : s < 3) (hv : v < 8) :
    offset s l v < 196608 ∧ offset s l v % 16 = 0 := by unfold offset; omega

theorem dest_ok (hs : s < 3) (hl : l < 128) (hj : j < 4) (hv : v < 8) :
    dest s l j v + 16 ≤ smBytes ∧ dest s l j v % 16 = 0 := by
  have := Layout.sw_line (.inl rfl) (offset s l v)
  have := Layout.sw_low 128 (offset s l v)
  unfold dest delta smBytes
  unfold offset at *
  omega

private theorem translate (x : Nat) (hy : y%1024 = 0) :
    Layout.sw 128 (x+y) = Layout.sw 128 x + y := by
  have h₁ := Layout.sw_line (.inl rfl) (x+y)
  have h₂ := Layout.sw_line (.inl rfl) x
  have low : Layout.sw 128 (x+y) % 2^10 = Layout.sw 128 x % 2^10 := by
    unfold Layout.sw
    rw [Nat.xor_mod_two_pow,Nat.xor_mod_two_pow,show (x+y)%2^10 = x%2^10 by omega,
      show (x+y)/128%(128/16) = x/128%(128/16) by omega]
  omega

theorem byte_at (hl : l < 128) (hj : j < 4) (hv : v < 8) (hx : x < 8) (hy : y < 2) :
    dest s l j v + (2*x+y) =
      Layout.kv s (l%64) (64*strip (l/64) j + 8*v+x) y := by
  have bound := strip_lt (b := l/64) (by omega) hj
  rw [Layout.kv,ite_eq_left (by omega),
    show (64*strip (l/64) j + 8*v+x)/64 = strip (l/64) j by omega,
    show (64*strip (l/64) j + 8*v+x)%64 = 8*v+x by omega]
  have e : 65536*s+8192*strip (l/64) j+128*(l%64)+2*(8*v+x)+y =
      (offset s l v + (16384*(l/64)+delta j))+(2*x+y) := by
    unfold offset strip delta; omega
  rw [e,Layout.sw_add _ (by unfold offset delta; omega),translate _ (by unfold delta; omega)]
  unfold dest; omega

theorem feature (hl : l < 128) (hj : j < 4) (hx : x < 64) :
    let e := 64*strip (l/64) j+x
    e < 512 ∧ e/128%2 = l/64 ∧ 128*(e/256)+e%128 = 64*j+x := by
  unfold strip; omega

theorem owner {e : Nat} (he : e < 512) :
    let j := 2*(e/256)+e/64%2
    j < 4 ∧ 64*strip (e/128%2) j + e%64 = e := by unfold strip; omega

theorem sw_addr (s l v : Nat) :
    Layout.sw 128 (1099511627776+adr (offset s l v)) =
      1099511627776+adr (Layout.sw 128 (offset s l v)) := by
  unfold adr
  rw [show 1099511627776+(1024+offset s l v) = offset s l v+(1099511627776+1024) by omega,
    translate _ (by decide)]
  omega

theorem mask112 (x : Nat) : x &&& 112 = 16*(x/16%8) := by
  have a : (x &&& 112) / 2^4 = x/16%8 := by
    rw [Nat.and_div_two_pow, show 112/2^4 = 2^3-1 from rfl,Nat.and_two_pow_sub_one_eq_mod]
  have b : (x &&& 112) % 2^4 = 0 := by
    rw [Nat.and_mod_two_pow, show 112%2^4 = 0 from rfl,Nat.and_zero]
  omega

theorem mask8064 (x : Nat) : x &&& 8064 = 128*(x/128%64) := by
  have a : (x &&& 8064) / 2^7 = x/128%64 := by
    rw [Nat.and_div_two_pow,show 8064/2^7 = 2^6-1 from rfl,Nat.and_two_pow_sub_one_eq_mod]
  have b : (x &&& 8064) % 2^7 = 0 := by
    rw [Nat.and_mod_two_pow,show 8064%2^7 = 0 from rfl,Nat.and_zero]
  omega

end Lachesis.SparseAttention.Output
