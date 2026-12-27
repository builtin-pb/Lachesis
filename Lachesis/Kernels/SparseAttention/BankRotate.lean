import Kernels.SparseAttention.BankCross

namespace Lachesis.SparseAttention.Bank
open Front Progress

variable {k : KLaunch} {d : KDecoded} {H : History k d} {t : Thread k} {z : Job}
  {n j : Nat} {e : H.E}

theorem freeBack (hz : z ∈ work k H.runs t.1) (ht : Issuer t) (hj : j < tiles k z.r)
    (h : Passed H e t (time (z.I+j)+137)) (back : Cross H t.1 e) :
    Reused H t.1 e 229456 (z.I+j) := by
  intro u hc hu
  have hw : 10 ≤ wp u := hu
  have a := h hz (.rotaryReady ht hj) (by omega) (by decide)
  have g := back rfl hc a hz (.rotaryFull hw hj) (by decide)
  exact g (show z ∈ work k H.runs u.1 by rw [hc]; exact hz)
    (.rotaryFree hw hj) (by omega) (by decide)

theorem rotateBack (hz : z ∈ work k H.runs t.1) (ht : 10 ≤ wp t) (hj : j < tiles k z.r)
    (h : Passed H e t (time (z.I+j)+102)) (pos : 0 < (z.I+j)) (back : Cross H t.1 e) :
    Reused H t.1 e 229536 (z.I+j) := by
  intro u hc hu
  have hw : Issuer u := hu
  obtain ⟨y,hy,x,hx,eq⟩ := tileAt hz hj (Nat.sub_le (z.I+j) 1)
  have a := h hz (.rotaryFree ht hj) (by omega) (by decide)
  rw [show z.I+j = y.I+x+1 by omega] at a ⊢
  have g := back rfl hc a hy (.rotaryDone hw hx) (by decide)
  exact g (show y ∈ work k H.runs u.1 by rw [hc]; exact hy)
    (.rotaryReady hw hx) (by omega) (by decide)


theorem scoredBack (hz : z ∈ work k H.runs t.1) (ht : wp t < 4) (hj : j < tiles k z.r)
    (h : Passed H e t (time (z.I+j)+206)) (back : Cross H t.1 e) :
    Reused H t.1 e 229544 (z.I+j) := by
  intro u hc hu
  have hw : Issuer u := hu
  have a := h hz (.scores ht hj) (by omega) (by omega)
  have g := back rfl hc a hz (.scoreFull hw hj) (by omega)
  exact g (show z ∈ work k H.runs u.1 by rw [hc]; exact hz)
    (.scoreFree hw hj) (by omega) (by decide)

theorem sendBack (hz : z ∈ work k H.runs t.1) (ht : wp t < 4) (hj : j < tiles k z.r)
    (h : Passed H e t (time (z.I+j)+244)) (pos : 0 < (z.I+j)) (back : Cross H t.1 e) :
    Reused H t.1 e 229552 (z.I+j) := by
  intro u hc hu
  have hw : Issuer u := hu
  obtain ⟨y,hy,x,hx,eq⟩ := tileAt hz hj (Nat.sub_le (z.I+j) 1)
  have a := h hy (.received ht hx) (by unfold Job.receive time; split <;> omega) (by omega)
  have g := back rfl hc a hy (.pvDone hw hx) (by omega)
  rw [show z.I+j = y.I+x+1 by omega]
  exact g (show y ∈ work k H.runs u.1 by rw [hc]; exact hy)
    (.pReady hw hx) (by omega) (by decide)

end Lachesis.SparseAttention.Bank
