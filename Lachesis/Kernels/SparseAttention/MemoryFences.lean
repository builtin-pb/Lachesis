import Kernels.SparseAttention.AtTick

/-! # Fences needed for recycling shared bytes

The issuer relays an acquired load through a commit by a real
release fence. Generic rotary copies have a proxy fence in the
producer and another in the consumer. -/

namespace Lachesis.SparseAttention.Memory
open Front

variable {k : KLaunch} {d : KDecoded}

structure Fences (H : History k d) : Prop where
  release : ∀ {t : Thread k} {i j o p : Nat} {u : H.E}, wp t = 8 →
    (o = 229400 ∨ o = 229408 ∨ o = 229536 ∨ o = 229552) →
    H.AtTick t i (.wait o p) → i < j → H.X.ev u = .own t (t,j) 0 (.issue .commit) →
    ∃ f n, i < n ∧ n < j ∧ H.X.ev f = .own t (t,n) 0 (.fence (.thread .release .cta))
  issuer : ∀ {t : Thread k} {i j p : Nat} {u : H.E} {op : AsyncOp}, wp t = 8 →
    H.AtTick t i (.wait 229536 p) → i < j → H.X.ev u = .own t (t,j) 0 (.issue op) →
    ∃ f n a m, i < n ∧ n < m ∧ m < j ∧
      H.X.ev f = .own t (t,n) 0 (.fence (.proxy (.sp .shared))) ∧
      H.X.ev a = .own t (t,m) 0 (.fence .tcAfter)
  reported : ∀ {t : Thread k} {i p seat : Nat}, 10 ≤ wp t → H.AtTick t i (.arrive 229536 p seat) →
    ∃ r, (H.runs t)[i]? = some r ∧ r.own = [[.issue .cpArrive]]
  rotary : ∀ {t : Thread k} {i j o p : Nat} {u : H.E}, 10 ≤ wp t →
    (o = 229456 ∨ o = 229424) → H.AtTick t i (.wait o p) → i < j →
    H.X.ev u = .own t (t,j) 0 (.issue .cpAsync) →
    ∃ f n, i < n ∧ n < j ∧ H.X.ev f = .own t (t,n) 0 (.fence (.proxy (.sp .shared)))

end Lachesis.SparseAttention.Memory
