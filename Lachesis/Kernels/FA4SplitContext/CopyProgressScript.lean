import Kernels.FA4SplitContext.CopyProgressLocal

/-! # Counting meetings, including the four elections of each query stage
Winner-only steps introduce no meeting. The two tests before a charge
have the same rank as its election, regardless of which lane wins. -/
namespace Lachesis.FA4SplitContext.Tile.Loader.Progress
open Front Flow Prepare
open Dispatch (Location)
variable {e : Env Reg Location} {x β n m z j a k b p r : Nat}
  {xs ys : List (Entry Location)} {s : Entry Location} {fp : List Location} {odd : Bool}

/-- Relative meeting number of transfer k, with the query stages after K0. -/
def turn (k : Nat) := if k=0 then 0 else 8+7*(k/2)+4*(k%2)
def ask (u : Nat) := 4+4*u
def endAt (n : Nat) := 8+7*n

inductive Probe (x β n : Nat) : Nat → List Location → Bool → Prop where
  | enter {k : Nat} (hk : k<2*n) (sel : Bool) :
      Probe x β n (β+turn k) (shared x (if sel then fullOff k else emptyOff k) 8)
        (Phase.odd .parity (producer k))
  | query {u : Nat} (hu : u<2) (sel : Bool) :
      Probe x β n (β+ask u) (shared x (if sel then 8*u else 16+8*u) 8) true
  | drain {k : Nat} (le : 2*n≤k) (lt : k<2*n+4) :
      Probe x β n (β+endAt n+1) (shared x (emptyOff k) 8) (Phase.odd .parity (producer k))
  | finish {o m : Nat} (where_ : o=2368 ∨ o=256 ∨ o=24 ∨ o=8) (late : β+endAt n≤ m) :
      Probe x β n m (shared x o 8) false

def Step (e : Env Reg Location) (x β n m : Nat) (s : Entry Location) :=
  Peer e s ∨ ∃ pc fp odd, s=observe pc fp odd ∧ Probe x β n m fp odd

structure Piece (e : Env Reg Location) (x β n m : Nat) (xs : List (Entry Location))
    (z : Nat) : Prop where
  count : m+meetings xs=z
  at_ : ∀ ⦃j s⦄, xs[j]?=some s → Step e x β n (m+meetings (xs.take j)) s

theorem Step.pulse (h : Step e x β n m s) : Soft.Pulse e s := by
  rcases h with ⟨peer,_⟩|⟨_,_,_,rfl,_⟩
  · exact peer.pulse
  exact .observe

namespace Piece

theorem append (first : Piece e x β n m xs a) (rest : Piece e x β n a ys z) :
    Piece e x β n m (xs++ys) z := by
  refine ⟨by rw [W15.meetings_append,←Nat.add_assoc,first.count,rest.count],?_⟩
  intro j s get
  by_cases early : j<xs.length
  · rw [List.getElem?_append_left early] at get
    rw [List.take_append_of_le_length early.le]
    exact first.at_ get
  rw [List.getElem?_append_right (by omega)] at get
  rw [List.take_append,List.take_of_length_le (by omega),W15.meetings_append,←Nat.add_assoc,first.count]
  exact rest.at_ get

theorem local_ (h : Peers e xs) (length : m+meetings xs=z) : Piece e x β n m xs z :=
  ⟨length,fun _ _ get => .inl (h _ (List.mem_of_getElem? get))⟩

theorem wait (poll : Probe x β n m fp odd) (tail : Piece e x β n m xs z) :
    Piece e x β n m (observe p fp odd :: xs) z := by
  refine ⟨by simpa only [show meetings (observe p fp odd::xs)=meetings xs from
    Nat.zero_add _] using tail.count,?_⟩
  intro j s get
  cases j with
  | zero =>
    cases get
    exact .inr ⟨_,_,_,rfl,poll⟩
  | succ j =>
    change Step e x β n (m+(0+meetings (xs.take j))) s
    rw [Nat.zero_add]
    exact tail.at_ get

theorem adjust (piece : Piece e x β n m xs z) (hm : m=a) (hz : z=b) :
    Piece e x β n a xs b := hm ▸ hz ▸ piece

end Piece
end Lachesis.FA4SplitContext.Tile.Loader.Progress
#print axioms Lachesis.FA4SplitContext.Tile.Loader.Progress.Piece.append
