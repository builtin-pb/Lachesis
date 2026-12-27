import Kernels.SparseAttention.BankRules

/-! # A pending wait rules out the next phase

Phase zero is waited on for empty buffers. A softmax lane first
waits on PV at phase one. A gatherer already waits at phase zero. -/

namespace Lachesis.SparseAttention.Bank
open Front Exec

variable {k : KLaunch} {d : KDecoded} {H : History k d} {t u : Thread k} {w : Address}
  {i j m n o p s : Nat} {e a q z : H.E} {v : Val} {b : MbCount} {c : Fin k.nctas}
open Progress

private def EmptyWait (o : Nat) (t : Thread k) : Prop :=
  o = 229456 ∨ o = 229544 ∨ (229600 ≤ o ∧ o < 229624) ∨
    (229464 ≤ o ∧ o < 229488 ∧ Gatherer t)

private theorem initial {y : Job} (f : Pulse t y (Progress.wait n o p))
    (cell : Cell o) (zero : p = 0) : EmptyWait o t := by
  have hi := cell.2
  cases f with
  | mainFree g _ => exact .inr (.inr (.inr ⟨by omega,by omega,g⟩))
  | _ => unfold EmptyWait; omega

private theorem zeroReturn {y : Job} (hy : y ∈ work k H.runs u.1)
    (h : Passed H e u n) (f : Pulse u y (give n o p s))
    (hc : t.1 = u.1) (ht : reads o t) (emp : EmptyWait o t) (back : Cross H u.1 e) :
    Returned H e t o p := by
  unfold EmptyWait at emp
  cases f with
  | scored hw hj => exact scoredBack hy hw hj h back t hc ht
  | masked hw hj => exact maskedBack hy hw hj h back t hc ht
  | rotaryDone hw hj => exact freeBack hy hw hj h back t hc ht
  | pvDone hw hj =>
    have g : Gatherer t := by rcases emp with _|_|_|⟨_,_,h⟩ <;> first | assumption | omega
    have hh : 0 < 2 := by decide
    have a := h hy (.mainReady hw hj hh) (by unfold Job.pv time; split <;> omega) (by omega)
    have seen := back rfl hc a hy (.box g hj hh (firstBox k _ _ _)) (by omega)
    exact seen (show y ∈ work k H.runs t.1 by rw [hc]; exact hy)
      (.mainFree g hj) (by omega) (by omega)
  | _ => omega

theorem Clock.after (C : Clock H) (atW : H.AtTick t i (.wait w.val p))
    (arr : (plan H t.1).arr w p s e) : Returned H e t w.val p := by
  obtain ⟨_,r⟩ := C.ranked atW w.2.1
  obtain ⟨_,_,f⟩ := r.when_
  have read := reader f w.2.1.2
  have early := (C.rules t.1).earlier H.ok e
  by_cases pos : 0 < p
  · exact C.readers arr early pos t rfl read
  obtain ⟨u,j,_,hc,h⟩ := arr
  obtain ⟨_,g⟩ := C.ranked h.site w.2.1
  obtain ⟨_,hy,a⟩ := g.when_
  rw [← hc] at early
  exact zeroReturn hy (h.passed C g (.inl rfl)) a hc.symm read
    (initial f w.2.1 (by omega)) (C.cross early)

end Lachesis.SparseAttention.Bank
