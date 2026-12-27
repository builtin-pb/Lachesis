import Kernels.DeepSeekRouter.Together
import Kernels.DeepSeekRouter.Producer.Joined

namespace Lachesis.Router.Producer.Election
open Front Lachesis.Flow Meet

variable {g : Gate} {S : Launches} {A B : Launched} {H : History g S A B}
    {t : S.Thread} {i n m k : Nat} {P : Tracks H}
    (E : Election P) (F : Frame H)

include F in
theorem saved_lt (ht : t.1.val = 0) (zero : group t = 0) (hn : n < 8)
    (past : ∀ u, Peers (S := S) t u → Through (P u) ( (P t).state (P t).cut ).meets)
    {e : H.E} {x} (ev : H.X.ev e = .own t (t,i) k x)
    (le : savedAt ((E.laneTrace t ht).detail zero).groups (Trace.start g A.ℓ t) n ≤ i)
    (hi : i ≤ (P t).cut) :
    stored ((E.laneTrace t ht).detail zero) n < 288 := by
  have bound : 16+2*n < rounds t := by rw [rounds,ite_eq_left zero]; omega
  have earlier : (E.laneTrace t ht).meetAt (16+2*n) < i := by
    have eq := ((E.laneTrace t ht).before_read zero hn).1
    omega
  have b := earlier.trans_le hi
  have s := (E.visit ht bound).valid
  have lt := strict (P := P t) s.offered.choose_spec (fun a _ h => (P t).running a h) b
  rw [s.ordinal] at lt
  exact (E.laneTrace t ht).stored_bound zero n hn (E.gathered F ht bound lt past b ev earlier)

end Lachesis.Router.Producer.Election
