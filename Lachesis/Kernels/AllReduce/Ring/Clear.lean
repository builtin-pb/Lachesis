import Kernels.AllReduce.Ring.Layout

/-!
# The clear loops' domains

Each active part is an interval of slots, possibly empty. A slot index
decomposes uniquely into a row, a lane in that row and a loop iteration,
and a word of the part into a slot and one of the four minima issued there.
The division uses the current launch's row count. The interval length
is from the preceding call.
-/

namespace Lachesis.AllReduce
open Front

namespace Calls

/-- Slot number within one clear loop, starting with each lane's slot. -/
def stride (n row lane k : Nat) : Nat := 896*row + lane + k*(896*n)

theorem stride_cover {n : Nat} (hn : 0 < n) (x : Nat) :
    ∃ row < n, ∃ lane < 896, ∃ k, stride n row lane k = x := by
  let a := x % (896*n)
  have h : a < 896*n := Nat.mod_lt _ (by omega)
  refine ⟨a/896, by omega, a%896, by omega, x/(896*n), ?_⟩
  rw [stride, show 896*(a/896)+a%896 = a by omega, Nat.mul_comm (x/(896*n))]
  exact Nat.mod_add_div _ _

theorem stride_unique {n row lane k row' lane' k' : Nat}
    (hr : row < n) (hl : lane < 896) (hr' : row' < n) (hl' : lane' < 896)
    (eq : stride n row lane k = stride n row' lane' k') :
    row = row' ∧ lane = lane' ∧ k = k' := by
  have it := congrArg (· / (896*n)) eq
  simp only [stride, Nat.add_mul_div_right _ _ (show 0 < 896*n by omega),
    Nat.div_eq_of_lt (show 896*row + lane < 896*n by omega),
    Nat.div_eq_of_lt (show 896*row' + lane' < 896*n by omega), Nat.zero_add] at it
  subst k'
  unfold stride at eq
  omega

/-- The update and rounded-up loop bound stay within 32 bits. -/
theorem stride_next {size due n x : Nat} (sz : size < 2^32) (d : due ≤ size)
    (hn : n ≤ 2048) (lt : x < (due+15)/16) : x + 896*n < 2^32 := by omega

/-! The threads of a warp stand at consecutive slots, and share the words of those below the loop's end, each taking four, one share apart. -/

/-- The first slot of the warp that stands at slot `x`. -/
def lead (x : Nat) : Nat := 32*(x/32)

/-- How many of the warp's slots lie below `stop`. -/
def share (stop x : Nat) : Nat := min 32 (stop - lead x)

/-- The word that the thread at slot `x` clears by its minimum `d`, counted from the start of the part. -/
def word (stop x d : Nat) : Nat := 4*lead x + (x%32 + d*share stop x)

variable {stop x y d d' : Nat}

theorem share_pos (lt : x < stop) : x%32 < share stop x ∧ share stop x ≤ 32 ∧ lead x + share stop x ≤ stop := by
  unfold share lead; omega

theorem word_lt (lt : x < stop) (hd : d < 4) : word stop x d < 4*stop := by
  have := share_pos lt
  unfold word
  interval_cases d <;> omega

theorem word_cover (lt : y < 4*stop) : ∃ x < stop, ∃ d < 4, word stop x d = y := by
  let c := min 32 (stop - 32*(y/128))
  let u := y - 128*(y/128)
  have hc : 0 < c := by unfold c; omega
  have hu : u < 4*c := by unfold u c; omega
  have small := Nat.mod_lt u hc
  have split := Nat.mod_add_div u c
  have le : c ≤ 32 := Nat.min_le_left _ _
  have top : 32*(y/128) + c ≤ stop := by unfold c; omega
  have same : lead (32*(y/128) + u%c) = 32*(y/128) := by unfold lead; omega
  refine ⟨32*(y/128) + u%c,by omega,u/c,Nat.div_lt_of_lt_mul (by omega),?_⟩
  rw [word,share,same,Nat.mul_comm (u/c)]
  change 4*(32*(y/128)) + ((32*(y/128)+u%c)%32 + c*(u/c)) = y
  omega

theorem word_unique (hx : x < stop) (hy : y < stop) (hd : d < 4) (hd' : d' < 4)
    (eq : word stop x d = word stop y d') : x = y ∧ d = d' := by
  have a := share_pos hx
  have b := share_pos hy
  have same : lead x = lead y := by
    unfold word lead at *
    interval_cases d <;> interval_cases d' <;> omega
  unfold word at eq
  rw [show share stop y = share stop x by rw [share,share,same],same] at eq
  rw [show share stop y = share stop x by rw [share,share,same]] at b
  have : x%32 = y%32 ∧ d = d' := by
    interval_cases d <;> interval_cases d' <;> omega
  unfold lead at same
  omega

end Calls

namespace Contract
variable {C : Calls} {S : Launches} {ds : List KDecoded} (hc : Contract C S ds)
    {j b p p' y y' : Nat}
include hc

private theorem clear_width (hp : p < (C.prior j).parts) :
    16 ∣ C.size / (C.prior j).parts ∧ (C.prior j).parts * (C.size / (C.prior j).parts) = C.size := by
  have := hc.room.2.1
  have := hc.prior_parts_le j
  rcases (show (C.prior j).parts = 1 ∨ (C.prior j).parts = 2 by omega) with eq | eq <;>
    rw [eq] <;> omega

/-- The two PTX bounds guards never discard a required slot. -/
theorem clear_range (hj : j ≤ C.rows.length) (hp : p < (C.prior j).parts) :
    16 ∣ (C.prior j).clearBase p ∧
    ((C.prior j).turn+2)%3 * C.size ≤ (C.prior j).clearBase p ∧
    (C.prior j).clearBase p + (C.prior j).due p ≤ (((C.prior j).turn+2)%3+1)*C.size := by
  obtain ⟨aligned,width⟩ := hc.clear_width hp
  have := (hc.prior_due_le hj hp).2
  rw [Calls.clearBase, C.prior_size]
  refine ⟨dvd_mul_of_dvd_right aligned _, ?_⟩
  have bound := Nat.mul_le_mul_right (C.size / (C.prior j).parts) (Nat.succ_le_of_lt hp)
  rw [Nat.succ_mul,width] at bound
  rw [Nat.add_mul, Nat.mul_assoc, width, Nat.succ_mul]
  omega

theorem clear_in (hj : j ≤ C.rows.length) (hp : p < (C.prior j).parts) :
    (C.prior j).clearBase p + 16*(((C.prior j).due p + 15)/16) ≤ 3*C.size := by
  have := (hc.prior_due_le hj hp).1
  have := (hc.clear_range hj hp).2.2
  have := Nat.mul_le_mul_right C.size (show ((C.prior j).turn+2)%3 + 1 ≤ 3 by omega)
  omega

theorem due_phase (hj : j ≤ C.rows.length) (d : Due (C.prior j) b) :
    j%3 = (C.phase b + 1)%3 := by
  obtain ⟨p,hp,hl,hu⟩ := d
  obtain ⟨-,a,z⟩ := hc.clear_range hj hp
  have div : b/C.size = ((C.prior j).turn+2)%3 :=
    Nat.div_eq_of_lt_le (a.trans hl) (hu.trans_le z)
  have ht := hc.turns.1
  rw [Calls.phase, div, C.prior_turn ht hj]
  omega

theorem clear_due (hj : j ≤ C.rows.length) (hp : p < (C.prior j).parts)
    (hy : y < 4*(((C.prior j).due p + 15)/16)) :
    Due (C.prior j) ((C.prior j).clearBase p + 4*y) := by
  have := (hc.prior_due_le hj hp).1
  refine ⟨p,hp,?_⟩
  unfold Calls.clearBase
  omega

theorem clear_cover (hj : j ≤ C.rows.length) (align : b%4 = 0) (d : Due (C.prior j) b) :
    ∃ p < (C.prior j).parts, ∃ y < 4*(((C.prior j).due p+15)/16),
      (C.prior j).clearBase p + 4*y = b := by
  obtain ⟨p,hp,hl,hu⟩ := d
  change (C.prior j).clearBase p ≤ b at hl
  change b < (C.prior j).clearBase p + _ at hu
  have := (hc.clear_range hj hp).1
  exact ⟨p,hp,(b-(C.prior j).clearBase p)/4,by omega,by omega⟩

theorem clear_unique (hj : j ≤ C.rows.length)
    (hp : p < (C.prior j).parts) (hy : y < 4*(((C.prior j).due p + 15)/16))
    (hp' : p' < (C.prior j).parts) (hy' : y' < 4*(((C.prior j).due p' + 15)/16))
    (eq : (C.prior j).clearBase p + 4*y = (C.prior j).clearBase p' + 4*y') :
    p = p' ∧ y = y' := by
  have before (a a' : Nat) (lt : a < a') :
      (C.prior j).clearBase a + C.size / (C.prior j).parts ≤ (C.prior j).clearBase a' := by
    unfold Calls.clearBase
    rw [C.prior_size, ← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ (by omega)
  have := hc.prior_due_le hj hp
  have := hc.prior_due_le hj hp'
  rcases lt_trichotomy p p' with lt | rfl | gt
  · have := before _ _ lt
    omega
  · omega
  · have := before _ _ gt
    omega

end Contract
end Lachesis.AllReduce
