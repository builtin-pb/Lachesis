import Kernels.FA4Backward.Post.Addresses

/-!
# Shared vectors in the converters

The two 64-column halves each occupy 16 KiB. As in FA4Causal's
`pieceAt`, the low three row bits permute the eight vectors in one
half-row. Here the base is 1024. Q includes both halves in the address
arithmetic. KV uses a store displacement of 16384 for the second half.
-/

namespace Lachesis.Backward.Post
open Front Setup Lachesis.Flow

set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

variable {S : Launches} {D : Setup S} {x : Grad} {t u : S.Thread}
  {r r' i j : Nat}

/-- Address before the XOR, with `i` counting vectors of eight BF16 values. -/
def plain (r i : Nat) := 1024 + 128*r + 16*(i%8) + 16384*(i/8)

def bank (r i : Nat) := 1024 + 16384*(i/8) + 128*r + 16*(i%8 ^^^ r%8)

/-- Store index in instruction order, starting at PC 263 on Q and 256 on KV. -/
def scatter (x : Grad) (t : S.Thread) (j : Nat) :=
  if x = .q then bank (tid t) j else bank (tid t) (j%8) + 16384*(j/8)

/-- Logical load index. Indices 1 through 15 precede index 0, which is
inside the first output store's guard. -/
def gather (t : S.Thread) (j : Nat) := bank (row t j) (tid t%16)

theorem scatter_eq (x : Grad) (t : S.Thread) (j : Nat) :
    scatter x t j = bank (tid t) j := by
  unfold scatter
  split
  · rfl
  simp only [bank,Nat.mod_mod,Nat.div_eq_of_lt (Nat.mod_lt j (by decide : 0 < 8))]
  omega

theorem bank_range (hr : r < 128) (hi : i < 16) :
    1024 ≤ bank r i ∧ bank r i + 16 ≤ 33792 ∧ bank r i % 16 = 0 := by
  have hx : i%8 ^^^ r%8 < 2^3 := Nat.xor_lt_two_pow (by omega) (by omega)
  unfold bank
  omega

/-- Sharing even one byte forces the whole vector, its row and its
logical column to be the same. -/
theorem bank_overlap (hr : r < 128) (hr' : r' < 128) (hi : i < 16) (hj : j < 16)
    (meet : ¬Apart (bank r i) 16 (bank r' j) 16) : r = r' ∧ i = j := by
  have hx : i%8 ^^^ r%8 < 2^3 := Nat.xor_lt_two_pow (by omega) (by omega)
  have hy : j%8 ^^^ r'%8 < 2^3 := Nat.xor_lt_two_pow (by omega) (by omega)
  unfold Apart bank at meet
  generalize ha : i%8 ^^^ r%8 = a at hx meet
  generalize hb : j%8 ^^^ r'%8 = b at hy meet
  have high : i/8 = j/8 := by omega
  obtain rfl : r = r' := by omega
  obtain rfl : a = b := by omega
  have low := congrArg (· ^^^ (r%8)) (ha.trans hb.symm)
  simp only [Nat.xor_assoc,Nat.xor_self,Nat.xor_zero] at low
  exact ⟨rfl,by omega⟩

theorem bank_eq (hr : r < 128) (hr' : r' < 128) (hi : i < 16) (hj : j < 16) :
    bank r i = bank r' j ↔ r = r' ∧ i = j := by
  constructor
  · intro eq
    apply bank_overlap hr hr' hi hj
    unfold Apart
    omega
  rintro ⟨rfl,rfl⟩
  rfl

/-! ## The three instructions before each vector access -/

private theorem mask (v : Nat) : v &&& 112 = 16*(v/16%8) := by
  apply Nat.ext_div_mod (n := 2^4)
  · rw [Nat.and_div_two_pow,show 112/2^4 = (2:Nat)^3-1 from rfl,Nat.and_two_pow_sub_one_eq_mod]
    omega
  rw [Nat.and_mod_two_pow,show 112%2^4 = (0:Nat) from rfl,Nat.and_zero]
  omega

private theorem small_xor : ∀ a < 8, ∀ b < 8, 16*a ^^^ 16*b = 16*(b ^^^ a) := by
  decide +kernel

private theorem bank_xor (r i : Nat) : 16*(r%8) ^^^ plain r i = bank r i := by
  have small : 16*(r%8) < 2^7 := by omega
  have high : (16*(r%8) ^^^ plain r i) / 2^7 = plain r i / 2^7 := by
    rw [Nat.xor_div_two_pow,Nat.div_eq_of_lt small,Nat.zero_xor]
  have low : (16*(r%8) ^^^ plain r i) % 2^7 = 16*(i%8 ^^^ r%8) := by
    rw [Nat.xor_mod_two_pow,Nat.mod_eq_of_lt small,
      show plain r i % 2^7 = 16*(i%8) by unfold plain; omega]
    exact small_xor _ (by omega) _ (by omega)
  have reconstruct := Nat.div_add_mod (16*(r%8) ^^^ plain r i) (2^7)
  rw [high,low] at reconstruct
  rw [← reconstruct]
  unfold plain bank
  omega

theorem swizzle (hr : r < 128) (hi : i < 16) :
    let a := plain r i
    let b := AluOp.apply (.shr 32 false) [a,3]
    let c := AluOp.apply (.and 32) [b,112]
    AluOp.apply (.xor 32) [c,a] = bank r i := by
  have ha : plain r i < 2^32 := by unfold plain; omega
  have hm : AluOp.apply (.and 32) [plain r i / 8,112] = 16*(r%8) := by
    rw [a_and (by rw [mask]; omega),mask]
    unfold plain
    omega
  dsimp only
  rw [a_shr_div (P := 8) (by decide),Nat.mod_eq_of_lt ha,hm,a_xor (by omega) ha,bank_xor]

/-! ## Reaching the input of the permutation -/

theorem Active.scatter_base (h : Active D x t) :
    AluOp.apply (.add 32) [1024,AluOp.apply (.shl 32) [tid t,7]] = 1024+128*tid t := by
  have ht := h.bounds.1
  rw [a_add,a_shl (P := 128) (by decide)]
  omega

theorem Active.scatter_add (h : Active D x t) (hj : j < 16) :
    AluOp.apply (.add 32) [1024+128*tid t,16*(j%8)+16384*(j/8)] = plain (tid t) j := by
  have ht := h.bounds.1
  rw [a_add,plain]
  omega

/-- The pointer register for KV 292–299 is reused from the first half. -/
theorem Active.scatter_disp (h : Active D x t) (hj : j < 16) :
    let reg := if x = .q then bank (tid t) j else bank (tid t) (j%8)
    let disp := if x = .q then 0 else 16384*(j/8)
    ofInt 32 ((reg : Int) + (disp : Int)) = scatter x t j := by
  have lim := bank_range h.bounds.1 hj
  have small : scatter x t j < 2^32 := by rw [scatter_eq]; omega
  dsimp only
  refine ofInt_add ?_ small
  simp only [scatter]
  split_ifs <;> omega

/-- Q 342 and 345–351, KV 301–308. The mask retains bits 4–6 and
14. Its operands and the shifts are functions of a seven-bit index. -/
theorem gather_base : ∀ i < 128,
    let a := AluOp.apply (.shr 32 false) [i,4]
    let b := AluOp.apply (.shl 32) [i,11]
    let c := AluOp.apply (.shl 32) [i,4]
    let d := AluOp.apply (.or 32) [c,b]
    let e := AluOp.apply (.and 32) [d,16496]
    let f := AluOp.apply (.shl 32) [a,7]
    let g := AluOp.apply (.or 32) [f,e]
    AluOp.apply (.add 32) [1024,g] = plain (i/16) (i%16) := by
  decide +kernel

theorem Active.gather_add (h : Active D x t) (hj : j < 16) :
    AluOp.apply (.add 32) [plain (tid t/16) (tid t%16),1024*j] =
      plain (row t j) (tid t%16) := by
  have ht := h.bounds.1
  rw [a_add]
  unfold row plain
  omega

theorem Active.gather_disp (h : Active D x t) (hj : j < 16) :
    ofInt 32 ((bank (row t j) (tid t%16) : Int)+0) = gather t j := by
  have lim := bank_range (h.row_lt hj) (Nat.mod_lt (tid t) (by decide : 0 < 16))
  unfold gather
  exact ofInt_add (by simp) (by omega)

end Lachesis.Backward.Post

#print axioms Lachesis.Backward.Post.gather_base
#print axioms Lachesis.Backward.Post.swizzle
