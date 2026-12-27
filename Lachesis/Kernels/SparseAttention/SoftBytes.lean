import Kernels.SparseAttention.SoftStore
import Kernels.SparseAttention.OutputLayout
import Kernels.SparseAttention.PeerByte

/-! # Ownership of shared bytes used for peer exchange

The first array abuts rotary at 204800 and P at 221184. The two
single-word arrays lie above the handle and end at the CLC reply.
This ownership identifies the producing thread independently of the
phase. The named barriers distinguish its successive writes. -/

namespace Lachesis.SparseAttention.Soft
open Front

variable {k : KLaunch} {s t : Thread k} {i j l v x y o o' a b : Nat}

theorem exchange_range (hs : wp s < 4) (hi : i < 8) (hx : x < 16) :
    let z := exchange (peer (wp s)) (ln s) i + x
    204800 ≤ z ∧ z < 221184 := by
  have h := peer_lt hs
  unfold exchange ln
  omega

theorem scalar_range (hs : wp s < 4) (base : a = 229664 ∨ a = 230176) (hx : x < 4) :
    229664 ≤ a+4*s.2.val+x ∧ a+4*s.2.val+x < 230688 := by
  unfold wp at hs
  omega

theorem exchange_owner (hs : wp s < 4) (ht : wp t < 4) (hi : i < 8) (hj : j < 8)
    (hx : x < 16) (hy : y < 16)
    (eq : sm s.1 (exchange (peer (wp s)) (ln s) i+x) =
      sm t.1 (exchange (peer (wp t)) (ln t) j+y)) :
    s = t ∧ i = j ∧ x = y := by
  obtain ⟨_,ct,slot⟩ := Loc.byte.inj eq
  have same : s.1 = t.1 := Fin.ext (Prod.mk.inj (Option.some.inj ct)).1
  have h1 : ln s < 32 := Nat.mod_lt _ (by decide)
  have h2 : ln t < 32 := Nat.mod_lt _ (by decide)
  unfold exchange at slot
  have warp : wp s = wp t := by
    have xy : peer (wp s) = peer (wp t) := by omega
    have inv := (by decide : ∀ w < 4, peer (peer w) = w)
    exact (inv _ hs).symm.trans ((congrArg peer xy).trans (inv _ ht))
  refine ⟨Prod.ext same (Fin.ext ?_),by omega,by omega⟩
  have lane : ln s = ln t := by omega
  unfold ln at lane
  unfold wp at warp
  omega

theorem scalar_owner (hs : wp s < 4) (ht : wp t < 4)
    (sa : a = 229664 ∨ a = 230176) (sb : b = 229664 ∨ b = 230176)
    (hx : x < 4) (hy : y < 4)
    (eq : sm s.1 (a+4*s.2.val+x) = sm t.1 (b+4*t.2.val+y)) :
    s = t ∧ a = b ∧ x = y := by
  obtain ⟨_,ct,slot⟩ := Loc.byte.inj eq
  have same : s.1 = t.1 := Fin.ext (Prod.mk.inj (Option.some.inj ct)).1
  unfold wp at hs ht
  exact ⟨Prod.ext same (Fin.ext (by omega)),by omega,by omega⟩

theorem PeerByte.kv (h : PeerByte o) (hs : a < 3) (hj : j < 64) (he : i < 576) (hy : y < 2) :
    Layout.kv a j i y ≠ o := by
  unfold PeerByte at h
  by_cases main : i < 512
  · have := Layout.main_range (s := a) hj main hy
    omega
  have := Layout.rotary_range (s := a) hj (by omega) he hy
  omega

theorem PeerByte.output (h : PeerByte o) (hs : a < 3) (hl : l < 128) (hj : j < 4)
    (hv : v < 8) (hx : x < 16) : Output.dest a l j v + x ≠ o := by
  have atByte := Output.byte_at (s := a) (x := x/2) (y := x%2) hl hj hv (by omega) (by omega)
  rw [Nat.div_add_mod] at atByte
  rw [atByte]
  have := Output.strip_lt (b := l/64) (by omega) hj
  exact h.kv hs (by omega) (by omega) (by omega)

theorem PeerByte.probability (h : PeerByte o) (hh : i < 64) (hj : j < 64) (hy : y < 2) :
    Layout.p i j y ≠ o := by
  have := Layout.p_range hh hj hy
  unfold PeerByte at h
  omega

/-- Mask slots, barrier words and handle, and the scheduler reply. -/
theorem PeerByte.control (h : PeerByte o)
    (control : 229376 ≤ o' ∧ o' < 229664 ∨ 230688 ≤ o') : o' ≠ o := by
  unfold PeerByte at h
  omega

end Lachesis.SparseAttention.Soft
#print axioms Lachesis.SparseAttention.Soft.exchange_owner
#print axioms Lachesis.SparseAttention.Soft.scalar_owner
#print axioms Lachesis.SparseAttention.Soft.PeerByte.output
