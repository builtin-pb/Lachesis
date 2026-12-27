import Kernels.SparseAttention.BankCross

/-! # Reuse across rows

The second gather waits for Q. The third, or the drain in a two-tile
row, waits for the softmax lanes to release the output buffer. -/

namespace Lachesis.SparseAttention.Bank
open Front Progress

variable {k : KLaunch} {d : KDecoded} {H : History k d} {t : Thread k} {z : Job}
  {n : Nat} {e : H.E}

theorem qBack (hz : z ∈ work k H.runs t.1) (ht : Issuer t) (h : Passed H e t n)
    (le : time z.I ≤ n) (pos : 0 < z.p) (back : Cross H t.1 e) : Reused H t.1 e 229416 z.p := by
  obtain ⟨y,hy,eq,el⟩ := prevRow hz pos
  have b := two_le_tiles k y.r
  intro u hc hu
  rw [← eq]
  rcases (show Issuer u ∨ Gatherer u from hu) with hw|hw
  · obtain rfl := one_issuer hw ht hc
    exact h hy (.qStart ht) (by unfold time at *; omega) (by decide)
  have hj : 1 < tiles k y.r := b
  have hh : 0 < 2 := by decide
  have a := h hy (.mainReady ht hj hh) (by unfold time at *; omega) (by omega)
  have g := back rfl hc a hy (.box hw hj hh (firstBox k _ _ _)) (by omega)
  have hy' : y ∈ work k H.runs u.1 := by rw [hc]; exact hy
  exact g hy' (.qFree hw) (by omega) (by decide)

theorem ropeBack (hz : z ∈ work k H.runs t.1) (ht : Issuer t) (h : Passed H e t n)
    (le : time z.I ≤ n) (pos : 0 < z.p) (back : Cross H t.1 e) : Reused H t.1 e 229424 z.p := by
  obtain ⟨y,hy,eq,el⟩ := prevRow hz pos
  have b := two_le_tiles k y.r
  intro u hc hu
  have hw : 10 ≤ wp u := hu
  rw [← eq]
  have hj : 0 < tiles k y.r := by omega
  have a := h hy (.rotaryReady ht hj) (by unfold time at *; omega) (by decide)
  have g := back rfl hc a hy (.rotaryFull hw hj) (by decide)
  exact g (show y ∈ work k H.runs u.1 by rw [hc]; exact hy)
    (.rotaryStart hw) (by simp) (by decide)

theorem drainBack (hz : z ∈ work k H.runs t.1) (ht : wp t < 4) (h : Passed H e (t) (time z.I+75))
    (pos : 0 < z.p) (back : Cross H t.1 e) : Reused H t.1 e 229560 z.p := by
  obtain ⟨y,hy,eq,el⟩ := prevRow hz pos
  intro u hc hu
  have hw : Gatherer u := hu
  rw [← eq]
  have a := h hy (.finished ht) (by rw [Job.endTile,el]; omega) (by decide)
  have g := back rfl hc a hy (.finish hw) (by decide)
  have b := two_le_tiles k y.r
  exact g (show y ∈ work k H.runs u.1 by rw [hc]; exact hy) (.storeFree hw)
    (by unfold Job.endTile time; split <;> omega) (by decide)

theorem finishBack (hz : z ∈ work k H.runs t.1) (ht : Gatherer t)
    (h : Passed H e t (time (z.endTile k)+11)) (pos : 0 < z.p) (back : Cross H t.1 e) :
    Reused H t.1 e 229568 z.p := by
  obtain ⟨y,hy,eq,el⟩ := prevRow hz pos
  intro u hc hu
  have hw : wp u < 4 := hu
  have b := two_le_tiles k z.r
  have a := h hz (.storeFree ht) (by unfold Job.endTile time; split <;> omega) (by decide)
  have g := back rfl hc a hz (.drain hw) (by decide)
  rw [← eq]
  exact g (show y ∈ work k H.runs u.1 by rw [hc]; exact hy) (.finished hw)
    (by rw [Job.endTile,el]; omega) (by decide)

end Lachesis.SparseAttention.Bank
