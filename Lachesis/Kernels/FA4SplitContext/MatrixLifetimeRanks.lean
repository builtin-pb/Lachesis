import Kernels.FA4SplitContext.MatrixReservePath
import Kernels.FA4SplitContext.MatrixRoomShape
import Kernels.FA4SplitContext.W15CountRank

/-! # The three allocator meetings in the instruction table of warp 12 -/
namespace Lachesis.FA4SplitContext.Tile.Matrix.Tensor
open Front Flow Exec Prepare
open Dispatch (Location Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {t : S.Thread} {s z : State} {r : Record}
  {x i j k m n q pc row col : Nat} {o : Offer} {ins : Offers}
  {e w d : H.E} {y : Ev Location}

namespace Seat

open W15 (Script Table OfferAt)

def Middle (u : List OfferAt) : Prop :=
  ∀ o ∈ u, ¬Room.sitePC o.1

theorem Middle.append {u v : List OfferAt} (left : Middle u) (right : Middle v) :
    Middle (u ++ v) := by
  intro x h
  exact (List.mem_append.mp h).elim (left _) (right _)

private theorem initial : Middle ([(1363,fun _ => 2),(1369,fun _ => loQ 1 0)] ++ scanOffers c) := by
  change Middle [(1363,_),(1369,_),(1406,_),(1428,_),(1432,_),(1436,_),(1440,_),(1444,_),(1448,_)]
  simp [Middle,Room.sitePC]

private theorem active (b : Nat) : Middle (choiceOffers c b ++ (firstOffers 0 ++ roundOffers k n)) := by
  refine Middle.append ?_ (Middle.append ?_ ?_)
  · unfold choiceOffers
    split <;> simp [Middle,Room.sitePC]
  · simp [firstOffers,Middle,Room.sitePC]
  induction n generalizing k with
  | zero => simp [roundOffers,Middle,Room.sitePC]
  | succ n ih =>
    rw [roundOffers]
    exact Middle.append (by simp [Middle,Room.sitePC]) (ih (k:=k+1))

def Ranks (K : Table) (stop : Nat) : Prop :=
  ∀ m, Room.sitePC (K.site m) → m = 6 ∨ m + 3 = stop ∨ m + 1 = stop

private theorem ranks (accept : List (Entry Location) → Prop) {u : List OfferAt}
    (mid : Middle u) : Ranks (agenda (([(1362,fun _ => Nat.pair 512 1336)] ++ u) ++ closeOffers)
      accept) (agendaEnd ([(1362,fun _ => Nat.pair 512 1336)] ++ u)) := by
  intro m site
  simp only [agenda] at site
  split at site
  next h =>
    have : m=0 ∨ m=1 ∨ m=2 ∨ m=3 ∨ m=4 ∨ m=5 := by omega
    rcases this with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [W15.opening,Room.sitePC] at site
  next h =>
    by_cases m6 : m = 6
    · exact .inl m6
    simp only [List.cons_append,List.nil_append] at site
    rw [show m-6 = (m-7)+1 by omega,List.getElem?_cons_succ] at site
    rcases lt_or_ge (m-7) u.length with lt|ge
    · rw [List.getElem?_append_left lt,List.getElem?_eq_getElem lt,Option.getD_some] at site
      exact (mid _ (List.getElem_mem lt) site).elim
    rw [List.getElem?_append_right ge] at site
    simp only [agendaEnd,closeOffers,List.length_append,List.length_cons,List.length_nil]
    have : m-7-u.length = 0 ∨ m-7-u.length = 1 ∨ m-7-u.length = 2 ∨ 3 ≤ m-7-u.length := by omega
    rcases this with r|r|r|r
    · omega
    · rw [r] at site
      exact (show ¬Room.sitePC 2160 from by simp [Room.sitePC]) site |>.elim
    · omega
    rw [List.getElem?_eq_none (by exact r)] at site
    exact (show ¬Room.sitePC 0 from by simp [Room.sitePC]) site |>.elim

theorem idle_ranks : Ranks (agenda (inactiveOffers c ++ closeOffers) (fun _ => True))
    (agendaEnd (inactiveOffers c)) := ranks _ (initial (c:=c))

theorem live_ranks (b : Nat) : Ranks
    (agenda (activeOffers c x b ++ closeOffers) (Received x))
    (agendaEnd (activeOffers c x b)) :=
  ranks _ (Middle.append (initial (c:=c)) (active (c:=c) b (k:=0) (n:=iterations c x b)))

theorem rank_eq {xs : List (Entry Location)} {u v : Entry Location}
    (hu : xs[i]? = some u) (hv : xs[j]? = some v) (unit : u.meets = 1) (unit' : v.meets = 1)
    (eq : meetings (xs.take i) = meetings (xs.take j)) : i=j := by
  rcases lt_trichotomy i j with lt|same|gt
  · have := W15.before_meet hu lt
    omega
  · exact same
  have := W15.before_meet hv gt
  omega

end Seat
end Lachesis.FA4SplitContext.Tile.Matrix.Tensor
#print axioms Lachesis.FA4SplitContext.Tile.Matrix.Tensor.Seat.live_ranks
