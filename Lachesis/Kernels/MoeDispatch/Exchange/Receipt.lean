import Kernels.MoeDispatch.Finish.Delivery
import Kernels.MoeDispatch.Launch.Access
import Kernels.MoeDispatch.Launch.Counts
import Kernels.MoeDispatch.Exchange.Handoff

/-! # The two banks of received counts

The address identifies the sender. Prepare clears the bank for the
next call, dispatch writes the current bank, and the two consumers
test their tickets against the current bank. -/

namespace Lachesis.Dispatch.Exchange
open Front Exec Finish

variable {S : Launches} {C : Calls} {H : History S C}

/-- Projection of the global classification onto the count words,
before deciding which bank the phase read selects. -/
structure Traffic (D : H.Sends) : Prop where
  writes : ∀ {r s x b w}, r < 8 → s < 8 → b < 4 → H.X.Writes w → ¬ H.X.IsInit w →
    H.X.In w (byte r (At.received x s+b)) →
    ∃ t : S.Thread, ∃ i k, (t.1.val/8%6 = 0 ∧ Prepare.Access H t i k w) ∨
      ∃ hk, Finish.Access H t (D.plan t hk).triggerAt (C.rows (t.1.val/48) (t.1.val%8))
        (D.plan t hk).last i k w
  reads : ∀ {r s x b e}, r < 8 → s < 8 → b < 4 → H.X.Reads e → ¬ H.X.IsInit e →
    H.X.In e (byte r (At.received x s+b)) →
    ∃ t : S.Thread, ∃ i k, (t.1.val/8%6 = 2 ∧ Sanitize.Access H t i k e) ∨
      (t.1.val/8%6 = 4 ∧ Stage.Access H t i k e)

/-- The actual weak load in the winning warp supplied the number
to be forwarded to r. -/
def CountValue (D : H.Sends) (j s r v : Nat) : Prop :=
  ∀ {t : S.Thread} {e hk}, t.1.val = launch j 1 s → t.2.2.val = r →
    (D.plan t hk).last.bid.chosen →
    H.X.ev e = .own t (t,countAt (D.plan t hk).triggerAt (C.rows j s) r+19) 0
      (.acc ⟨heapBytes t.1.val s (At.sent r) 4,
        .read .weak .ret ((D.plan t hk).last.count.value.told.own 0)⟩) →
    (D.plan t hk).last.count.value.get 0 % 2^32 = v

/-- The next bank of the destination rank, written once per call. -/
def Clear (H : History S C) (j s r : Nat) (w : H.E) : Prop :=
  ∃ t : S.Thread, t.1.val = launch j 0 r ∧ t.2.2.val = s ∧
    H.X.ev w = .own t (t,Prepare.joinAt (entry t.1.val) s+18) 0
      (.acc ⟨heapBytes t.1.val r (At.received (C.before+j+1) s) 4,.write .weak (2^32-1)⟩) ∧
    ∃ P : H.Prefix t (fun _ => True), P.Aligned ∧ ∃ x,
      (P.recd (Prepare.joinAt (entry t.1.val) s+18)).own[0]? = some [x]

/-- The current bank, written by the winning dispatch warp on s. -/
def Copy (D : H.Sends) (j s r : Nat) (w : H.E) : Prop :=
  ∃ t : S.Thread, ∃ hk, t.1.val = launch j 1 s ∧ t.2.2.val = r ∧ (D.plan t hk).last.bid.chosen ∧
    AtStep H t (countAt (D.plan t hk).triggerAt (C.rows j s) r+23) 0 w

/-- Either of the two consumers on the destination rank. -/
def Taken (H : History S C) (j r : Nat) (e : H.E) : Prop :=
  ∃ t : S.Thread, H.X.thOf e = some t ∧ (t.1.val = launch j 2 r ∨ t.1.val = launch j 4 r) ∧
    H.X.Plain e ∧ H.X.proxy e = .generic

structure Receipts (D : H.Sends) (F : Flags H) where
  clock : Clock H
  election : D.Election
  fences : Fences F
  dispatch : ∀ j s r, F.sent (2*j) s r = D.Sent j s r
  cleared : ∀ {j s r},
    (∀ t : S.Thread, ∃ q k e, H.X.ev e = .own t q k .exit) →
    (∀ t : S.Thread, t.1.val/8%6 = 0 → ∃ P : H.Prefix t (fun _ => True), P.Aligned) →
    j < C.count → r < 8 → s < 8 → ∃ w, Clear H j s r w
  writes : ∀ {r s x b w}, r < 8 → s < 8 → b < 4 → H.X.Writes w → ¬ H.X.IsInit w →
    H.X.In w (byte r (At.received x s+b)) →
    (∃ j, (C.before+j+1)%2 = x%2 ∧ Clear H j s r w) ∨
    (∃ j, (C.before+j)%2 = x%2 ∧ Copy D j s r w)
  reads : ∀ {r s x b e}, r < 8 → s < 8 → b < 4 → H.X.Reads e → ¬ H.X.IsInit e →
    H.X.In e (byte r (At.received x s+b)) →
    ∃ j, (C.before+j)%2 = x%2 ∧ Taken H j r e

end Lachesis.Dispatch.Exchange
