import Kernels.SparseAttention.BankCross

namespace Lachesis.SparseAttention.Bank
open Front Progress

variable {k : KLaunch} {d : KDecoded} {H : History k d} {t : Thread k} {z : Job}
  {n j : Nat} {e : H.E}

theorem pvBack (hz : z ∈ work k H.runs t.1) (ht : Issuer t) (hj : j < tiles k z.r)
    (h : Passed H e t (z.pv k j+1)) (pos : 0 < ((z.I+j)/3)) (back : Cross H t.1 e) :
    Reused H t.1 e (229464+8*((z.I+j)%3)) ((z.I+j)/3) := by
  intro u hc hu
  have hw : wp u < 4 ∨ Gatherer u := by
    unfold reads at hu; split_ifs at hu <;> first | assumption | omega
  have uz : z ∈ work k H.runs u.1 := by rw [hc]; exact hz
  rcases hw with hw|hw
  · have a := h hz (.pReady ht hj) (by omega) (by decide)
    have g := back rfl hc a hz (.pFull hw hj) (by decide)
    obtain ⟨y,hy,x,hx,eq⟩ := tileAt hz hj (Nat.sub_le (z.I+j) 3)
    have ring : (z.I+j)%3 = (y.I+x)%3 := by omega
    have roll : (z.I+j)/3 = (y.I+x)/3+1 := by omega
    rw [ring,roll]
    exact g (show y ∈ work k H.runs u.1 by rw [hc]; exact hy)
      (.received hw hx) (by unfold Job.receive time; split <;> omega) (by omega)
  · have hh : 0 < 2 := by decide
    have a := h hz (.mainReady ht hj hh) (by unfold Job.pv time; split <;> omega) (by omega)
    have g := back rfl hc a hz (.box hw hj hh (firstBox k _ _ _)) (by omega)
    exact g uz (.mainFree hw hj) (by omega) (by omega)

private theorem reads_main {h : Nat} (hh : h < 2)
    (hu : reads (229488+16*((z.I+j)%3)+8*h) t) : Issuer t := by
  unfold reads at hu
  split_ifs at hu <;> first | assumption | omega

theorem announceBack {b : Nat} (hb : b < 2) (hz : z ∈ work k H.runs t.1) (ht : Issuer t) (hj : j < tiles k z.r)
    (h : Passed H e t (time (z.I+j)+139+2*b)) (pos : 0 < ((z.I+j)/3)) (back : Cross H t.1 e) :
    Reused H t.1 e (229488+16*((z.I+j)%3)+8*b) ((z.I+j)/3) := by
  intro u hc hu
  obtain rfl := one_issuer (reads_main hb hu) ht hc
  obtain ⟨y,hy,x,hx,eq⟩ := tileAt hz hj (Nat.sub_le (z.I+j) 3)
  have ring : (z.I+j)%3 = (y.I+x)%3 := by omega
  have roll : (z.I+j)/3 = (y.I+x)/3+1 := by omega
  rw [ring,roll]
  exact h hy (.mainReady ht hx hb) (by unfold time; omega) (by omega)

theorem boxBack {b v : Nat} (hb : b < 2) (hz : z ∈ work k H.runs t.1) (ht : Gatherer t) (hj : j < tiles k z.r)
    (h : Passed H e t (time (z.I+j)+102+16*b+v)) (pos : 0 < ((z.I+j)/3)) (back : Cross H t.1 e) :
    Reused H t.1 e (229488+16*((z.I+j)%3)+8*b) ((z.I+j)/3) := by
  intro u hc hu
  have hw := reads_main hb hu
  obtain ⟨y,hy,x,hx,eq⟩ := tileAt hz hj (Nat.sub_le (z.I+j) 3)
  have ring : (z.I+j)%3 = (y.I+x)%3 := by omega
  have roll : (z.I+j)/3 = (y.I+x)/3+1 := by omega
  have a := h hz (.mainFree ht hj) (by omega) (by omega)
  rw [ring,roll] at a ⊢
  have g := back rfl hc a hy (.pvDone hw hx) (by omega)
  exact g (show y ∈ work k H.runs u.1 by rw [hc]; exact hy)
    (.mainReady hw hx hb) (by unfold Job.pv time; split <;> omega) (by omega)

end Lachesis.SparseAttention.Bank
