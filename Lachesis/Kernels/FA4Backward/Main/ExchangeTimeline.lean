import Kernels.FA4Backward.Main.ExchangeLife

/-! # All orders of the dS exchange -/

namespace Lachesis.Backward.Main.Exchange
open Front Setup Exec Script
open FA4Causal (sm sm_eq)

set_option maxRecDepth 12000
set_option maxHeartbeats 1100000

variable {S : Launches} {D : Setup S} {t u : S.Thread} {H : History S}
  {pos : S.Thread → Nat → Nat} {e y o v w a q z : H.E} {i j k n m c d p r : Nat}
  {x : Ev Place} {l : Place}

variable {r' : Record} {st : List (Lachesis.Access Place Nat .unit)}
  {b : Lachesis.Access Place Nat .unit} {z' : Loc}
local notation "I" => ids S.Thread (Nat × Nat) (Nat × Nat) Place S.host

open FA4Causal (spot)
open Load
variable {g s h : Nat} {act : Act} {v' : Val} {rec : Record}

theorem timeline (path : Evidence D H pos)
    (rounds : ∀ t, Active D t → ∀ k, Cluster.Events H (Cluster.sites D pos) t k) :
    Timeline D H pos := by
  refine ⟨?_,?_,?_,fun hc {_ _ _ _} => lifetime path rounds hc⟩
  · intro i e c p r he
    cases r with
    | copy z => exact z.fill path he
    | mma z => exact supply path z he
  · intro i j w e c p z x hw he
    cases z with
    | put a =>
      cases x with
      | copy b => exact ⟨b.feed a path hw he,fun lt => a.after_copy path b lt hw he⟩
      | mma b => exact ⟨fun le => local_input path b a le hw he,fun lt => a.after_read path b lt hw he⟩
    | peer a =>
      cases x with
      | copy b => exact (apart_copy a b hw he).elim
      | mma b => exact ⟨fun le => peer_input path b a le hw he,fun lt => a.after_read path b lt hw he⟩
  intro i j w y c p z x hw hy lt
  cases z with
  | put a =>
    cases x with
    | put b => exact a.reuse b path hw hy lt
    | peer b => exact (b.disjoint a hy hw).elim
  | peer a =>
    cases x with
    | put b => exact (a.disjoint b hw hy).elim
    | peer b => exact a.reuse b path lt hw hy

end Lachesis.Backward.Main.Exchange
#print axioms Lachesis.Backward.Main.Exchange.timeline
