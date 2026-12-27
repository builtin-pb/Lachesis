import Kernels.DeepSeekRouter.Spec

/-! # Numbers at each publication

The slots can name any halfword, including out-of-range experts. Histograms
count the slots in each rank, and the atomic tickets refine each bucket.
Only the numeric invariants used to walk this thread appear here. -/

namespace Lachesis.Router.Cluster
open Front

structure Values (k : KLaunch) where
  expert : Nat → Nat
  ticket : Nat → Nat
  hist : Nat → Nat → Nat
  issued : ∀ i < 8 * rows k, expert i < 256 → ticket i < hist (i/256) (expert i)
  empty : ∀ r < 8, ∀ e < 256, rows k ≤ 8*r → hist r e = 0
  total : ∀ e < 256, ((List.range 8).map fun r => hist r e).sum = count k expert e
  fits : upTo k expert 256 ≤ capacity k

namespace Values
variable {k : KLaunch} (V : Values k)

def rankBase (r e : Nat) : Nat := ((List.range r).map fun b => V.hist b e).sum

def base (r e : Nat) : Nat := first k V.expert e + V.rankBase r e

def place (i : Nat) : Nat := V.base (i / 256) (V.expert i) + V.ticket i

theorem rank_succ (r e : Nat) :
    V.rankBase (r+1) e = V.rankBase r e + V.hist r e := by
  simp [rankBase,List.range_succ]

theorem rank_mono {e i j : Nat} (h : i ≤ j) : V.rankBase i e ≤ V.rankBase j e := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => rw [V.rank_succ]; exact ih.trans (Nat.le_add_right _ _)

theorem rank_bound {r e : Nat} (hr : r ≤ 8) (he : e < 256) :
    V.rankBase r e ≤ count k V.expert e := by
  rw [← V.total _ he]
  exact V.rank_mono hr

theorem count_bound (e : Nat) : count k V.expert e ≤ 8 * rows k := by
  unfold count
  exact (List.length_filter_le _ _).trans (List.length_range (n:=8 * rows k)).le

theorem hist_bound {r e : Nat} (hr : r < 8) (he : e < 256) :
    V.hist r e ≤ 8 * rows k := by
  have h := V.rank_bound hr he
  rw [V.rank_succ] at h
  exact (Nat.le_add_left _ _).trans (h.trans (V.count_bound _))

theorem place_after (i : Nat) : first k V.expert (V.expert i) ≤ V.place i :=
  (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)

theorem place_before {i : Nat} (hi : i < 8 * rows k) (hs : rows k ≤ 256)
    (he : V.expert i < 256) : V.place i < stop k V.expert (V.expert i) := by
  have h := V.rank_bound (show i / 256 + 1 ≤ 8 by omega) he
  rw [V.rank_succ] at h
  have ht := V.issued i hi he
  unfold place base stop
  omega

theorem up_succ (e : Nat) :
    upTo k V.expert (e + 1) = upTo k V.expert e + tilesOf k V.expert e := by
  simp [upTo,List.range_succ]

theorem up_mono {e f : Nat} (h : e ≤ f) : upTo k V.expert e ≤ upTo k V.expert f := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => rw [V.up_succ]; exact ih.trans (Nat.le_add_right _ _)

theorem up_bound {e : Nat} (h : e ≤ 256) : upTo k V.expert e ≤ capacity k :=
  (V.up_mono h).trans V.fits

theorem stop_le {e : Nat} (ht : 0 < tile k) :
    stop k V.expert e ≤ first k V.expert (e + 1) := by
  rw [stop,first,first,V.up_succ,Nat.add_mul]
  apply Nat.add_le_add_left
  unfold tilesOf
  have h := Nat.mod_lt (count k V.expert e + tile k - 1) ht
  have m := Nat.mod_add_div (count k V.expert e + tile k - 1) (tile k)
  rw [Nat.mul_comm]
  omega

end Values
end Lachesis.Router.Cluster
