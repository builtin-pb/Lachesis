import Kernels.MoeDispatch.Finish.Election
import Kernels.MoeDispatch.Launch.Access

/-! # The local counters

The done and sent words have the same sequence of writers. A single
prepare lane zeros the word, then dispatch threads increment it. Each
write classification retains its issuing thread in the relevant grid.
-/

namespace Lachesis.Dispatch
open Front Exec Exchange

variable {S : Launches} {C : Calls} {H : History S C}

def Reset (H : History S C) (j r o : Nat) (e : H.E) : Prop :=
  ∃ t : S.Thread, ∃ i k, t.1.val = launch j 0 r ∧ Prepare.Access H t i k e ∧
    H.X.ev e = .own t (t,i) k (.acc ⟨heapBytes t.1.val r o 4,.write .weak 0⟩)

def Increment (H : History S C) (j r o : Nat) (w : Wr) (e : H.E) : Prop :=
  ∃ t : S.Thread, ∃ i v, t.1.val = launch j 1 r ∧ H.PastGrid e ∧
    H.X.ev e = .own t (t,i) 0 (.acc ⟨heapBytes t.1.val r o 4,
      .rmw (.strong (.relaxed,w) .gpu) (.atom (.alu (.add 32)) [1] 4) (some .ret) v⟩)

namespace History.Sends
variable (D : H.Sends)

/-- Each of the three accesses is classified before interpreting any
ticket or last-arrival predicate. -/
structure Counter : Prop where
  plans : ∀ t : S.Thread, t.1.val/8%6 = 0 → ∃ P : H.Prefix t (fun _ => True), P.Aligned
  done : ∀ {r b}, r < 8 → b < 4 → ∀ ⦃e⦄, H.X.Writes e → ¬H.X.IsInit e →
    H.X.In e (byte r (At.done+b)) →
    (∃ j, Reset H j r At.done e) ∨
    ∃ t : S.Thread, ∃ hk, t.1.val%8 = r ∧ t.2.2.val = 0 ∧ C.rows (t.1.val/48) r ≠ 0 ∧
      AtStep H t ((D.plan t hk).triggerAt+9) 0 e
  sent : ∀ {r q b}, r < 8 → q < 8 → b < 4 → ∀ ⦃e⦄, H.X.Writes e → ¬H.X.IsInit e →
    H.X.In e (byte r (At.sent q+b)) →
    (∃ j, Reset H j r (At.sent q) e) ∨
    ∃ j, Increment H j r (At.sent q) .relaxed e

end History.Sends
end Lachesis.Dispatch
