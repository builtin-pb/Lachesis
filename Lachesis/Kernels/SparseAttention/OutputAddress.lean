import Kernels.SparseAttention.OutputRegs
import Kernels.SparseAttention.Arithmetic

/-! # Address arithmetic for the eight shared vectors of each batch -/

namespace Lachesis.SparseAttention.Output
open Front Lachesis.Flow

variable {k : KLaunch} {t : Thread k} {s l v x j : Nat}

theorem gen_add (hs : s < 3) (hv : v < 8) :
    AluOp.apply (.add 64) [generic s l 0,16*v] = generic s l v := by
  rw [a_add]; unfold generic adr offset; omega

theorem gen_xor (hs : s < 3) (hv : v < 8) :
    AluOp.apply (.xor 64) [
      AluOp.apply (.and 64) [AluOp.apply (.shr 64 false) [generic s l v,3],112],
      generic s l v] = 1099511627776+adr (Layout.sw 128 (offset s l v)) := by
  have h : generic s l v < 2^64 := by unfold generic adr offset; omega
  rw [a_shr_div (P := 8) rfl,Nat.mod_eq_of_lt h,a_and (by rw [mask112]; omega),
    mask112,a_xor (by omega) h,Nat.xor_comm,← sw_addr]
  rw [show generic s l v/8/16 = generic s l v/128 by omega]; rfl

theorem small (hs : s < 3) (hv : v < 8) : adr (Layout.sw 128 (offset s l v)) < 2^24 := by
  have := Layout.sw_line (.inl rfl) (offset s l v)
  have := offset_ok (l := l) hs hv
  unfold adr; omega

theorem local_sub (hx : x < 2^24) :
    AluOp.apply (.sub 64) [1099511627776+x,1099511627776] = x := by
  rw [a_sub_nat (by omega) (by omega)]; omega

theorem local_cmp (hx : x < 2^24) :
    AluOp.apply (.setp .lt 64 false) [x,16777216] = 1 := by rw [a_ltu,ind_one (by omega)]

theorem local_add (hx : x < 2^24) : AluOp.apply (.add 64) [x,0] = x := by rw [a_add]; omega

theorem local_div (hx : x < 2^24) : AluOp.apply (.div 64 false) [x,1] = x := by
  rw [a_div_nat (by omega) (by decide),Nat.div_one]

theorem local_cvt (hx : x < 2^24) : AluOp.apply (.cvt 32 64 false) [x] = x := by rw [a_cvt]; omega

theorem half_off (hl : l < 128) :
    AluOp.apply (.and 32) [AluOp.apply (.shl 32) [l,8],16384] = 16384*(l/64) := by
  rw [a_shl (P := 256) rfl,a_bit (k := 14) (y := 16384) (w := 32) rfl (by decide)]; omega

theorem first_dest (hs : s < 3) (hl : l < 128) (hv : v < 8) :
    AluOp.apply (.add 32) [adr (Layout.sw 128 (offset s l v)),16384*(l/64)] =
      adr (dest s l 0 v) := by
  have h := small (l := l) hs hv
  rw [a_add]; unfold dest delta; unfold adr at *; omega

theorem next_dest (hs : s < 3) (hl : l < 128) (hj : j < 4) (hv : v < 8) :
    AluOp.apply (.add 32) [adr (dest s l 0 v),delta j] = adr (dest s l j v) := by
  have h := small (l := l) hs hv
  rw [a_add]; unfold dest delta; unfold adr at *; omega

theorem send_test (hw : wp t < 4) :
    AluOp.apply (.setp .gt 32 true) [wp t,1] = ind (1 < wp t) := by
  rw [a_gts,signed32 (by decide),signed32 (by omega)]
  simp only [Int.ofNat_lt]

def testReg : Nat → Nat | 0 => 1674 | 1 => 1925 | 2 => 2131 | _ => 2337

noncomputable def done (t : Thread k) (s j : Nat) (live : Bool) (a : Nat) : Regs :=
  [(testReg j,ind (1 < wp t))] ++
    (if j = 3 then [] else dead (j+1) live) ++ shared live a ++
    (if j = 0 then [] else [(1915,source t s)]) ++ addresses s t.2

end Lachesis.SparseAttention.Output
