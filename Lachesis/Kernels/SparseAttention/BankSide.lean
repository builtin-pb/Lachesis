import Kernels.SparseAttention.BankCross

namespace Lachesis.SparseAttention.Bank
open Front Progress

variable {k : KLaunch} {d : KDecoded} {H : History k d} {t : Thread k} {z : Job}
  {n j : Nat} {e : H.E}

theorem maskBack (hz : z ∈ work k H.runs t.1) (ht : wp t = 9 ∧ ln t < 8) (hj : j < tiles k z.r)
    (h : Passed H e t (time (z.I+j)+101)) (pos : 0 < ((z.I+j)/3)) (back : Cross H t.1 e) :
    Reused H t.1 e (229576+8*((z.I+j)%3)) ((z.I+j)/3) := by
  intro u hc hu
  have hw : wp u < 4 := by unfold reads at hu; split_ifs at hu <;> first | assumption | omega
  obtain ⟨y,hy,x,hx,eq⟩ := tileAt hz hj (Nat.sub_le (z.I+j) 3)
  have ring : (z.I+j)%3 = (y.I+x)%3 := by omega
  have roll : (z.I+j)/3 = (y.I+x)/3+1 := by omega
  have a := h hz (.maskFree ht.1 ht.2 hj) (by omega) (by omega)
  rw [ring,roll] at a ⊢
  have g := back rfl hc a hy (.masked hw hx) (by omega)
  exact g (show y ∈ work k H.runs u.1 by rw [hc]; exact hy)
    (.mask hw hx) (by omega) (by omega)

theorem maskedBack (hz : z ∈ work k H.runs t.1) (ht : wp t < 4) (hj : j < tiles k z.r)
    (h : Passed H e t (time (z.I+j)+208)) (back : Cross H t.1 e) :
    Reused H t.1 e (229600+8*((z.I+j)%3)) ((z.I+j)/3) := by
  intro u hc hu
  have hw : wp u = 9 ∧ ln u < 8 := by unfold reads at hu; split_ifs at hu <;> first | assumption | omega
  have a := h hz (.mask ht hj) (by omega) (by omega)
  have g := back rfl hc a hz (.maskFull hw.1 hw.2 hj) (by omega)
  exact g (show z ∈ work k H.runs u.1 by rw [hc]; exact hz)
    (.maskFree hw.1 hw.2 hj) (by omega) (by omega)


theorem scoreBack (hz : z ∈ work k H.runs t.1) (ht : Issuer t) (hj : j < tiles k z.r)
    (h : Passed H e t (time (z.I+j)+143)) (pos : 0 < ((z.I+j)/3)) (back : Cross H t.1 e) :
    Reused H t.1 e (229432+8*((z.I+j)%3)) ((z.I+j)/3) := by
  intro u hc hu
  have hw : wp u < 4 := by unfold reads at hu; split_ifs at hu <;> first | assumption | omega
  obtain ⟨y,hy,x,hx,eq⟩ := tileAt hz hj (Nat.sub_le (z.I+j) 3)
  have ring : (z.I+j)%3 = (y.I+x)%3 := by omega
  have roll : (z.I+j)/3 = (y.I+x)/3+1 := by omega
  obtain ⟨v,hv,l,hl,prev⟩ := tileAt hz hj (Nat.sub_le (z.I+j) 1)
  have a := h hz (.scoreFree ht hj) (by omega) (by decide)
  rw [show z.I+j=v.I+l+1 by omega] at a
  have g := back rfl hc a hv (.scored hw hl) (by decide)
  rw [ring,roll]
  exact g (show y ∈ work k H.runs u.1 by rw [hc]; exact hy)
    (.scores hw hx) (by unfold time; omega) (by omega)

end Lachesis.SparseAttention.Bank
