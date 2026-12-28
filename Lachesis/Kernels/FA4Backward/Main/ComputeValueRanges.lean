import Kernels.FA4Backward.Main.ComputeValueEncounter
import Kernels.FA4Backward.Main.ComputeValueReclaim

/-! # The only change of accumulator shape is in columns 64 through 127

A later score writer cannot pass the current use of P as A. The
analogous separation holds for dP and dS. For a high score cell the
backward step into dQ needs the retrospective announcement. -/

namespace Lachesis.Backward.Main.Tensor
open Front Setup Exec Issuer

set_option maxHeartbeats 1800000
set_option maxRecDepth 16000

variable {S : Launches} {D : Setup S} {H : History S} {t u : S.Thread}
  {pos : S.Thread → Nat → Nat} {i j x y d r c k n g z : Nat}
  {a e : H.E} {w : Grad}

theorem stat_mono (le : i ≤ j) (x : Nat) : lastStat i x ≤ lastStat j x := by
  unfold lastStat scoreAt gvAt
  split_ifs <;> omega

theorem stat_strict (lt : i < j) (x : Nat) : lastStat i x < lastStat j x := by
  unfold lastStat scoreAt gvAt
  split_ifs <;> omega

theorem consumer_lower (D : Setup S) (t : S.Thread) (x : Nat) (le : i ≤ j)
    (hj : j < work D t) (k : Nat) :
    consumeAt D t i x ≤ kvAt D t j x k := by
  unfold consumeAt kvAt dvAt dkAt more
  split_ifs <;> omega

theorem consumer_older (D : Setup S) (t : S.Thread) (x : Nat)
    (lt : i < j) (hk : k < 8) : kvAt D t i x k < lastStat j x := by
  unfold lastStat kvAt scoreAt gvAt dvAt dkAt
  split_ifs <;> omega

theorem Matrix.separate (u : Matrix D H pos t c r d a z i)
    (b : Matrix D H pos t c r d e y j) (ne : z ≠ y) :
    z=0 ∧ y=64 ∨ z=64 ∧ y=0 := by
  have left : z=0 ∨ z=64 ∨ z=128 ∨ z=256 ∨ z=384 := by cases u.step <;> omega
  have right : y=0 ∨ y=64 ∨ y=128 ∨ y=256 ∨ y=384 := by cases b.step <;> omega
  have := u.lo
  have := u.hi
  have := b.lo
  have := b.hi
  split_ifs at * <;> omega

theorem Matrix.low (y : Matrix D H pos t c r d e z k)
    (hx : x < 2) (lo : 256*x ≤ d) (up : d < 256*x+64) :
    ∃ s j, s < work D t ∧ j < 8 ∧ k = if x=0 then scoreAt s j else gvAt s j := by
  have hl := y.lo
  have hu := y.hi
  cases y.step with
  | @score s j hs hj =>
    exact ⟨s,j,hs,hj,(ite_eq_left (by change d < 0+128 at hu; omega : x=0)).symm⟩
  | @gv s j hs hj =>
    exact ⟨s,j,hs,hj,(ite_eq_right (by split_ifs at hu <;> omega : x≠0)).symm⟩
  | query | value | key => split_ifs at hu <;> omega

theorem Matrix.past_low (y : Matrix D H pos t c r d e z k)
    (hx : x < 2) (lo : 256*x ≤ d) (up : d < 256*x+64)
    (past : lastStat i x < k) (hj : j < 8) : kvAt D t i x j < k := by
  obtain ⟨s,q,hs,hq,rfl⟩ := y.low hx lo up
  unfold lastStat scoreAt gvAt at past
  unfold kvAt scoreAt gvAt dvAt dkAt
  split_ifs at * <;> omega

theorem Matrix.past_stat (y : Matrix D H pos t c r d e z k)
    (hx : x < 2) (lo : 256*x ≤ d) (up : d < 256*x+128)
    (past : lastStat i x < k) :
    consumeAt D t i x ≤ k ∨
      x=0 ∧ ∃ s, i=s+1 ∧ dqAt D t s 0 0 ≤ k := by
  have hl := y.lo
  have hu := y.hi
  cases y.step with
  | value | key => split_ifs at hu <;> omega
  | score | gv =>
    left
    unfold lastStat scoreAt gvAt at past
    unfold consumeAt dvAt dkAt
    simp only [scoreAt,gvAt] at *
    split_ifs at * <;> omega
  | @query s q j hs hq hj =>
    have yes : x=0 := by change d < 64+64 at hu; omega
    subst x
    by_cases mid : i=s+1
    · right
      exact ⟨rfl,s,mid,by unfold dqAt; omega⟩
    left
    simp only [lastStat,consumeAt,↓reduceIte] at past ⊢
    unfold scoreAt dqAt at past
    unfold dvAt dqAt
    split_ifs at * <;> omega

theorem Matrix.before_final (y : Matrix D H pos t c r d e z k)
    (lo : (if w=.v then 128 else 384) ≤ d)
    (up : d < (if w=.v then 128 else 384) + 128) : k ≤ lastFinal D t w := by
  have hl := y.lo
  have hu := y.hi
  cases y.step with
  | score | gv | query => split_ifs at * <;> omega
  | value _ _ =>
    change d < 128+128 at hu
    have hv : w=.v := by by_contra h; rw [ite_eq_right h] at lo; omega
    rw [lastFinal,ite_eq_left hv]
    unfold dvAt
    split_ifs <;> omega
  | key _ _ =>
    have hk : w≠.v := by intro h; rw [ite_eq_left h] at up; omega
    rw [lastFinal,ite_eq_right hk]
    unfold dkAt more
    rw [ite_eq_left (show work D t-1 = work D t-1 by rfl)]
    split <;> omega

end Lachesis.Backward.Main.Tensor
#print axioms Lachesis.Backward.Main.Tensor.Matrix.past_low
#print axioms Lachesis.Backward.Main.Tensor.Matrix.past_stat
#print axioms Lachesis.Backward.Main.Tensor.Matrix.before_final
