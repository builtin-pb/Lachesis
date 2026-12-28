import Kernels.FA4Backward.Post.Addresses

/-!
# Global pointer arithmetic in the converters

The load pointers are formed at Q 19–34 and KV 18–25. Their immediate
displacements are covered by `Active.source_disp`. The store pointers
use the same row test at Q 441 and KV 397, repeated every ten lines.
Only the final pointer needs a bound on the wide modular arithmetic.
-/

namespace Lachesis.Backward.Post
open Front Setup Lachesis.Flow

set_option maxRecDepth 8192
set_option maxHeartbeats 900000

variable {S : Launches} {D : Setup S} {t : S.Thread} {x : Grad} {j : Nat}

private theorem or_low {k v u w : Nat} (hv : v < 2^k) (hw : 2^k*u+v < 2^w) :
    AluOp.apply (.or w) [v,2^k*u] = 2^k*u+v := by
  change (v ||| 2^k*u) % 2^w = _
  rw [Nat.or_comm,← Nat.two_pow_add_eq_or_of_lt hv,Nat.mod_eq_of_lt hw]

private theorem or_high {k v u w : Nat} (hv : v < 2^k) (hw : 2^k*u+v < 2^w) :
    AluOp.apply (.or w) [2^k*u,v] = 2^k*u+v := by
  change (2^k*u ||| v) % 2^w = _
  rw [← Nat.two_pow_add_eq_or_of_lt hv,Nat.mod_eq_of_lt hw]

theorem wide {v : Nat} (hv : v < 2^32) :
    AluOp.apply (.cvt 64 32 false) [v] = v := by
  rw [a_cvt,Nat.mod_eq_of_lt hv,Nat.mod_eq_of_lt (by omega)]

/-! ## Accumulator reads -/

theorem Active.tile_shift (h : Active D x t) :
    AluOp.apply (.shl 32) [tile D x t,14] = 16384*tile D x t ∧
      16384*tile D x t + offset x (tid t) < 2^31 := by
  have hm := h.limits.1
  have hi := h.bounds.1
  rw [a_shl (P := 16384) (by decide)]
  unfold offset
  split <;> omega

private theorem low_row (i : Nat) : (4*i &&& 252) = 4*(i%64) := by
  apply Nat.ext_div_mod (n := 2^2)
  · rw [Nat.and_div_two_pow,show 252/2^2 = (2:Nat)^6-1 from rfl,Nat.and_two_pow_sub_one_eq_mod]
    omega
  rw [Nat.and_mod_two_pow,show 252%2^2 = (0:Nat) from rfl,Nat.and_zero]
  omega

/-- Q 23, 25–28. Bit six selects the second 64-row half of this tile. -/
theorem Active.query_offset (h : Active D .q t) :
    let u := AluOp.apply (.shl 32) [tid t,7]
    let v := AluOp.apply (.shl 32) [tid t,2]
    let lo := AluOp.apply (.and 32) [v,252]
    let hi := AluOp.apply (.and 32) [u,8192]
    AluOp.apply (.or 32) [lo,hi] = offset .q (tid t) := by
  have hi := h.bounds.1
  have lo : AluOp.apply (.and 32) [AluOp.apply (.shl 32) [tid t,2],252] = 4*(tid t%64) := by
    rw [a_shl (P := 4) (by decide),Nat.mod_eq_of_lt (by omega),Nat.mul_comm (tid t)]
    rw [a_and (by rw [low_row]; omega),low_row]
  have high : AluOp.apply (.and 32) [AluOp.apply (.shl 32) [tid t,7],8192] =
      8192*(tid t/64) := by
    rw [a_bit (w := 32) (y := 8192) (k := 13) rfl (by decide),a_shl (P := 128) (by decide)]
    omega
  dsimp only
  rw [lo,high]
  exact or_low (w := 32) (k := 13) (u := tid t/64) (v := 4*(tid t%64)) (by omega) (by omega)

theorem Active.kv_offset (h : Active D x t) (hx : x ≠ .q) :
    AluOp.apply (.or 32) [AluOp.apply (.shl 32) [tid t,2],16384*tile D x t] =
      16384*tile D x t + offset x (tid t) := by
  have ht := h.bounds.1
  have hm := h.limits.1
  rw [a_shl (P := 4) (by decide),Nat.mod_eq_of_lt (by omega),Nat.mul_comm (tid t),
    offset,ite_eq_right hx]
  exact or_low (w := 32) (k := 14) (u := tile D x t) (v := 4*tid t) (by omega) (by omega)

theorem Active.query_base (h : Active D .q t) :
    let a := Buffer.accum .q
    let u := AluOp.apply (.madLo 64) [D.c.stride a,group D .q t,16384*tile D .q t]
    let v := AluOp.apply (.madLo 64) [D.c.plane a,batch D .q t,u]
    let w := AluOp.apply (.add 64) [v,offset .q (tid t)]
    let z := AluOp.apply (.shl 64) [w,2]
    AluOp.apply (.add 64) [D.c.base a,z] = source D .q t 0 := by
  dsimp only
  rw [a_add,a_shl (P := 4) (by decide),a_add,a_mad,a_mad]
  simp only [Nat.add_mod_mod,Nat.mod_add_mod,Nat.mod_mul_mod]
  conv => rhs; rw [← Nat.mod_eq_of_lt (h.source_access (by decide : 0 < 32)).lt]
  apply congrArg (· % 2^64)
  rw [source,show displacement .q 0 = 0 from rfl]
  ring

theorem Active.kv_base (h : Active D x t) (hx : x ≠ .q) :
    let a := Buffer.accum x
    let u := AluOp.apply (.madLo 64) [D.c.stride a,group D x t,16384*tile D x t + offset x (tid t)]
    let v := AluOp.apply (.madLo 64) [D.c.plane a,batch D x t,u]
    let z := AluOp.apply (.shl 64) [v,2]
    AluOp.apply (.add 64) [D.c.base a,z] = source D x t 0 := by
  dsimp only
  rw [a_add,a_shl (P := 4) (by decide),a_mad,a_mad]
  simp only [Nat.add_mod_mod,Nat.mod_mul_mod]
  conv => rhs; rw [← Nat.mod_eq_of_lt (h.source_access (by decide : 0 < 32)).lt]
  apply congrArg (· % 2^64)
  have z : displacement x 0 = 0 := by simp [displacement,hx]
  rw [source,z]
  ring

/-! ## Rows, guard and column at the BF16 stores -/

theorem Active.store_row (h : Active D x t) (hj : j < 16) :
    AluOp.apply (.or 32) [tid t/16,8*j] = row t j := by
  have hi := h.bounds.1
  rw [row,Nat.add_comm]
  exact or_low (k := 3) (w := 32) (u := j) (v := tid t/16) (by omega) (by omega)

private theorem low_col (i : Nat) : (8*i &&& 120) = 8*(i%16) := by
  apply Nat.ext_div_mod (n := 2^3)
  · rw [Nat.and_div_two_pow,show 120/2^3 = (2:Nat)^4-1 from rfl,Nat.and_two_pow_sub_one_eq_mod]
    omega
  rw [Nat.and_mod_two_pow,show 120%2^3 = (0:Nat) from rfl,Nat.and_zero]
  omega

theorem Active.store_column (h : Active D x t) :
    AluOp.apply (.and 32) [AluOp.apply (.shl 32) [tid t,3],120] = column t := by
  have hi := h.bounds.1
  rw [a_shl (P := 8) (by decide),Nat.mod_eq_of_lt (by omega),Nat.mul_comm (tid t)]
  rw [a_and (by rw [low_col]; omega),low_col,column]

theorem Active.store_left (h : Active D x t) :
    AluOp.apply (.sub 32) [height D.c x,AluOp.apply (.shl 32) [tile D x t,7]] = left D x t := by
  have hm := h.limits.1
  have hh := h.limits.2.2.2
  have pos := h.remaining.1
  unfold left at pos ⊢
  rw [a_shl (P := 128) (by decide),Nat.mod_eq_of_lt (by omega),Nat.mul_comm (tile D x t)]
  exact a_sub_nat (by omega) (by omega)

theorem Active.store_guard (h : Active D x t) (hj : j < 16) :
    AluOp.apply (.setp .ge 32 true) [row t j,left D x t] = ind (left D x t ≤ row t j) ∧
    AluOp.apply (.setp .ge 32 true) [column t,128] = 0 := by
  have hr := h.row_lt hj
  have hc : column t < 128 := by unfold column; omega
  have hl := h.remaining.2.1
  rw [a_ges,a_ges,toInt_small (by omega : row t j < 2^31),toInt_small hl,
    toInt_small (by omega : column t < 2^31),toInt_small (by decide : 128 < 2^31)]
  constructor
  · unfold ind
    split_ifs <;> omega
  exact ind_zero (by omega)

theorem Active.query_row_base (h : Active D .q t) :
    AluOp.apply (.or 64) [32*tile D .q t,tid t/64] = 32*tile D .q t + tid t/64 := by
  have hi := h.bounds.1
  have hm := h.limits.1
  exact or_high (k := 5) (w := 64) (u := tile D .q t) (v := tid t/64) (by omega) (by omega)

theorem Active.kv_row_base (h : Active D x t) :
    AluOp.apply (.or 64) [128*tile D x t,tid t/16] = 128*tile D x t + tid t/16 := by
  have hi := h.bounds.1
  have hm := h.limits.1
  exact or_high (k := 7) (w := 64) (u := tile D x t) (v := tid t/16) (by omega) (by omega)

/-- Store zero uses the base directly. Stores one through fifteen add
two query tokens or eight key tokens per step. -/
theorem Active.row_step (h : Active D x t) (hj : j < 16) :
    let a := if x = .q then 32*tile D x t + tid t/64 else 128*tile D x t + tid t/16
    let b := if x = .q then 2*j else 8*j
    AluOp.apply (.add 64) [a,b] = a+b := by
  have hi := h.bounds.1
  have hm := h.limits.1
  dsimp only
  rw [a_add]
  apply Nat.mod_eq_of_lt
  split_ifs <;> omega

theorem Active.query_live (h : Active D .q t) (hj : j < 16) :
    row t j < left D .q t :=
  (h.row_lt hj).trans_le (h.remaining.2.2 rfl)

/-! ## Final pointers -/

theorem Active.query_dest (h : Active D .q t) (hj : j < 16) :
    let c := D.c
    let a := AluOp.apply (.madLo 64) [512,group D .q t,column t]
    let b := AluOp.apply (.madLo 64) [c.rows .q*c.channels .q*128,batch D .q t,a]
    let d := AluOp.apply (.madLo 64) [128,tid t/16%4,b]
    let e := AluOp.apply (.madLo 64) [32*tile D .q t+tid t/64+2*j,1024*c.heads,d]
    let f := AluOp.apply (.shl 64) [e,1]
    AluOp.apply (.add 64) [c.base (.result .q),f] = dest D .q t j := by
  have live := h.query_live hj
  have hd : row t j/4 = tid t/64 + 2*j := by unfold row; omega
  have hl : row t j%4 = tid t/16%4 := by unfold row; omega
  dsimp only
  rw [a_add,a_shl (P := 2) (by decide),a_mad,a_mad,a_mad,a_mad]
  simp only [Nat.add_mod_mod,Nat.mod_mul_mod]
  conv => rhs; rw [← Nat.mod_eq_of_lt (h.dest_access live).lt]
  apply congrArg (· % 2^64)
  dsimp only [dest,cell,Call.matrix,Call.rows,Call.channels]
  rw [ite_eq_left rfl,ite_eq_left rfl,hd,hl]
  ring

theorem Active.kv_dest (h : Active D x t) (hx : x ≠ .q) (live : row t j < left D x t) :
    let c := D.c
    let a := AluOp.apply (.madLo 64) [128,group D x t,column t]
    let b := AluOp.apply (.madLo 64) [c.rows x*c.channels x*128,batch D x t,a]
    let e := AluOp.apply (.madLo 64) [128*tile D x t+tid t/16+8*j,128*c.heads,b]
    let f := AluOp.apply (.shl 64) [e,1]
    AluOp.apply (.add 64) [c.base (.result x),f] = dest D x t j := by
  have count : D.c.channels x = D.c.heads := by
    cases x with
    | q => exact (hx rfl).elim
    | k | v => rfl
  dsimp only
  rw [a_add,a_shl (P := 2) (by decide),a_mad,a_mad,a_mad]
  simp only [Nat.add_mod_mod,Nat.mod_mul_mod]
  conv => rhs; rw [← Nat.mod_eq_of_lt (h.dest_access live).lt]
  apply congrArg (· % 2^64)
  dsimp only [dest,cell,Call.matrix]
  rw [ite_eq_right hx,ite_eq_right hx,count,row]
  ring

end Lachesis.Backward.Post

#print axioms Lachesis.Backward.Post.Active.query_dest
#print axioms Lachesis.Backward.Post.Active.kv_dest
