import Kernels.SparseAttention.Contract

/-! # The launch and its work distribution -/

namespace Lachesis.SparseAttention
open Front

structure Setup (k : KLaunch) (d : KDecoded) : Prop where
  host : Contract k
  admits : k.Admits d
  dec : decodeKernelText text = .ok d

abbrev Thread (k : KLaunch) := Fin k.nctas × Fin k.nthreads
abbrev env (k : KLaunch) (d : KDecoded) (t : Thread k) := (k.prog d).env t
abbrev wp {k : KLaunch} (t : Thread k) : Nat := t.2.val / 32
abbrev ln {k : KLaunch} (t : Thread k) : Nat := t.2.val % 32
abbrev Rec := StepOut Loc


variable {k : KLaunch} {d : KDecoded}

namespace Setup
variable (s : Setup k d)
include s

theorem nctas : k.nctas = rows k := by
  simp [KLaunch.nctas, PTX.vol, s.host.grid.2, rows]

theorem nthreads : k.nthreads = 384 := by
  rw [KLaunch.nthreads, s.host.block]
  rfl

theorem cta (t : Thread k) : t.1.val < rows k := by rw [← s.nctas]; exact t.1.isLt
theorem thread (t : Thread k) : t.2.val < 384 := by
  exact lt_of_lt_of_eq t.2.isLt s.nthreads

theorem warp (t : Thread k) : wp t < 12 := by
  have := s.thread t
  unfold wp
  omega

theorem rows_lt : rows k < 2^22 := by
  have := s.host.room .q
  simp only [Arr.size] at this
  omega

theorem pool_lt : pool k < 2^28 := by
  have := s.host.room .kv
  simp only [Arr.size] at this
  omega

theorem area (a : Arr) : a.addr k + a.size k < 2^64 := by
  obtain ⟨A,ha,hp,hq⟩ := s.host.buffers a
  exact lt_of_le_of_lt hq (s.admits.below A ha)

theorem tiles_le {r : Nat} (hr : r < rows k) : tiles k r ≤ 32 := by
  have := s.host.bounded r hr
  unfold tiles
  omega

theorem index_lt {r t j : Nat} (hr : r < rows k) (ht : t < tiles k r) (hj : j < 64) :
    64*t+j < 2048 := by
  have := s.tiles_le hr
  omega

end Setup

theorem two_le_tiles (k : KLaunch) (r : Nat) : 2 ≤ tiles k r := le_max_left ..

end Lachesis.SparseAttention
