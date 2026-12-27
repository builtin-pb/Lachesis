import Kernels.SparseAttention.BankRotate
import Kernels.SparseAttention.BankBuffer
import Kernels.SparseAttention.BankRowsBack
import Kernels.SparseAttention.BankSide

/-! # Each reuse follows every reader of the previous phase -/

namespace Lachesis.SparseAttention.Bank
open Front Progress

variable {k : KLaunch} {d : KDecoded} {H : History k d} {t : Thread k} {z : Job}
  {n o p s i m : Nat} {e : H.E} {c : Fin k.nctas} {w : Address}

theorem reused (hz : z ∈ work k H.runs t.1) (h : Passed H e t n)
    (pos : 0 < p) (pulse : Pulse t z (give n o p s)) (hi : o < 229624)
    (back : Cross H t.1 e) : Reused H t.1 e o p := by
  cases pulse with
  | issue | announce | ack => omega
  | rope1 ht | rope2 ht | ropeAnn ht =>
    intro u hc hu
    obtain rfl := one_issuer hu ht hc
    obtain ⟨y,hy,eq,el⟩ := prevRow hz pos
    have b := two_le_tiles k y.r
    rw [← eq]
    exact h hy (.ropeReady ht) (by unfold time; omega) (by decide)
  | qLoad ht _ | qAnn ht =>
    intro u hc hu
    obtain rfl := one_issuer hu ht hc
    obtain ⟨y,hy,eq,el⟩ := prevRow hz pos
    have b := two_le_tiles k y.r
    rw [← eq]
    exact h hy (.qReady ht) (by unfold time; omega) (by decide)
  | ropeDone hw => exact ropeBack hz hw h (by omega) pos back
  | qDone hw => exact qBack hz hw h (by omega) pos back
  | finish hw => exact finishBack hz hw h pos back
  | drain hw => exact drainBack hz hw h pos back
  | maskFull hw hl hj => exact maskBack hz ⟨hw,hl⟩ hj h pos back
  | masked hw hj => exact maskedBack hz hw hj h back
  | rotaryDone hw hj => exact freeBack hz hw hj h back
  | rotaryFull hw hj => exact rotateBack hz hw hj h pos back
  | scored hw hj => exact scoredBack hz hw hj h back
  | scoreFull hw hj => exact scoreBack hz hw hj h pos back
  | pFull hw hj => exact sendBack hz hw hj h pos back
  | pvDone hw hj => exact pvBack hz hw hj h pos back
  | mainAnn hw hj hh => exact announceBack hh hz hw hj h pos back
  | box hw hj hh _ => exact boxBack hh hz hw hj h pos back

theorem Clock.readers (C : Clock H) (a : (plan H c).arr w p s e)
    (early : (plan H c).Earlier H.X e) (pos : 0 < p) : Reused H c e w.val p := by
  obtain ⟨t,i,s,ht,h⟩ := a
  subst c
  obtain ⟨n,r⟩ := C.ranked h.site w.2.1
  obtain ⟨z,hz,f⟩ := r.when_
  exact reused hz (h.passed C r (.inl rfl)) pos f w.2.1.2 (C.cross early)

theorem Clock.reuse (C : Clock H) (a : (plan H c).arr w (p+1) s e)
    (early : (plan H c).Earlier H.X e) : ∃ q, (plan H c).wait w (p+1) q ∧ H.X.Before q e :=
  (C.readers a early (by omega)).some

end Lachesis.SparseAttention.Bank
