import Proofs.Router.Keys

/-!
# What the lanes send at the router's meetings

The first seven warp meetings include the CTA barrier. Warp zero has
four more pairs for group selection, eight for expert selection and
five butterfly shuffles. The invariant on a low-word offer refers to
that lane's preceding high-word offer in the same warp.
-/

namespace Lachesis.Router

def meetingPc (m : Nat) : Nat :=
  [6,138,141,150,153,157,173,
   192,195,206,209,219,222,232,235,
   358,361,376,379,394,397,412,415,
   358,361,376,379,394,397,412,415,
   616,618,620,622,624].getD m 0

/-- The common choice made by the election at PC 157 in a full instance. -/
def leader (u : Nat → Offers) : Nat :=
  ((List.finRange 32).findSome? fun q => (u 5 q).map (·.arg)).getD 0

def groupLow (m : Nat) : Prop := 8 ≤ m ∧ m ≤ 14 ∧ m % 2 = 0
def expertLow (m : Nat) : Prop := 16 ≤ m ∧ m ≤ 30 ∧ m % 2 = 0

/-- The obligations of one lane. The index bounds on a selected key are
deduced from these obligations for *all* lanes, including padding lanes. -/
structure Sent (u : Nat → Offers) (w m : Nat) (q : Fin 32) (o : Offer) : Prop where
  site : o.site = meetingPc m
  word : o.arg < 2^32
  warp : m = 0 → o.arg = w
  pick : m = 5 → o.arg < 32
  bar : m = 6 → o.arg = 0
  group : groupLow m → ∃ x, Key.Group q x ∧ Key.Offered (u (m-1)) (u m) q x
  expert : expertLow m → ∃ x, Key.Good 287 x ∧ Key.Offered (u (m-1)) (u m) q x

/-- Each lane was present and sent a permitted operand. -/
def Gathered (u : Nat → Offers) (w m : Nat) : Prop :=
  ∀ q, ∃ o, u m q = some o ∧ Sent u w m q o

namespace Gathered
variable {u : Nat → Offers} {w m : Nat}

theorem sent (h : Gathered u w m) {q : Fin 32} {o : Offer} (he : u m q = some o) : Sent u w m q o := by
  obtain ⟨_,ho,hs⟩ := h q
  rw [he,Option.some.injEq] at ho; subst o; exact hs

theorem max_lt (h : Gathered u w m) : reduxOf (.max 32 false) 0 (u m) < 2^32 :=
  Key.redux_lt fun _ _ he => (h.sent he).word

theorem groups (h : Gathered u w m) (hm : groupLow m) :
    65535 - 8 ≤ reduxOf (.max 32 false) 0 (u m) ∧ reduxOf (.max 32 false) 0 (u m) ≤ 65535 :=
  Key.group_range (h := u (m-1)) fun q => (h q).choose_spec.2.group hm

theorem experts (h : Gathered u w m) (hm : expertLow m) :
    65535 - 287 ≤ reduxOf (.max 32 false) 0 (u m) ∧ reduxOf (.max 32 false) 0 (u m) ≤ 65535 :=
  Key.expert_range (h := u (m-1)) fun q => (h q).choose_spec.2.expert hm

theorem elected (h : Gathered u w 5) (x : Nat) :
    ((List.finRange 32).findSome? fun q => (u 5 q).map (·.arg)).getD x = leader u ∧ leader u < 32 := by
  obtain ⟨o,ho,hp⟩ := h 0
  unfold leader
  rw [show List.finRange 32 = (0 :: (List.finRange 32).tail : List (Fin 32)) by decide]
  simp only [
    List.findSome?_cons, ho, Option.map_some, Option.getD_some]
  exact ⟨trivial,hp.pick rfl⟩

end Gathered

end Lachesis.Router
