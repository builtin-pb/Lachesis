import Kernels.TopkMask.LaneTail
import Kernels.TopkMask.LaneLast
import Kernels.TopkMask.LaneFinish

/-! # The exit marks of a whole group

Once the launch's threads have exited, each of the three leaders has
performed its final mark. We use the same issued suffix for the leader
ticket, the flag and all clearing stores.
-/

namespace Lachesis.TopkMask.History
open Front Exec
variable {S : Launches} {H : History S} {t : S.Thread}

namespace Trace.Finish
variable {T : H.Trace t} (F : T.Finish)

def markEvent : Ev (Option Nat × Loc) :=
  .acc ⟨stateWord t 3080,.rmw (.strong (.relaxed,.relaxed) .gpu)
    (.atom (.alu (.add 32)) [1] 4) (some .ret) (F.ticket.1.own 0)⟩

def loaded := (F.reply.1.own 0).loaded 4 (F.reply.2.num 0)

end Trace.Finish

structure Exits (H : History S) (κ : Fin S.launches.length) (g : Nat)
    (T : ∀ t, H.Trace t) (F : ∀ t, (T t).Finish)
    (A : Finset H.E) (phase cta : H.E → Nat) (N : Nat) : Prop where
  valid : g < groups S.launches[κ].ℓ
  present : ∀ t : S.Thread, t.1 = κ → H.Present t
  whole : ∀ t : S.Thread, t.1 = κ → (T t).path.count = (T t).seq.full.length
  uniform : H.UniformFlag
  leader : ∀ t : S.Thread, t.1 = κ → t.2.1.val / 3 = g → t.2.2.val = 0 →
    ((T t).seq.atRow (T t).seq.count).phase + 1 = N ∧
    Radix.Transfer H.X (F t).value (F t).loaded ∧
    ∀ a, H.X.ev a = .own t (t,(T t).path.pos ((T t).seq.endPos+2)) 0 (F t).markEvent →
      a ∈ A ∧ phase a + 1 = N ∧ cta a = t.2.1.val % 3

def Releases (H : History S) (κ : Fin S.launches.length) (g : Nat)
    (T : ∀ t, H.Trace t) (F : ∀ t, (T t).Finish) (A : Finset H.E) : Prop :=
  ∀ (t : S.Thread) w, t.1 = κ → H.Word w t 0 (3104*g+3080) → w ∉ A →
    t.2.1.val / 3 = g ∧ t.2.2.val = 0 ∧ Reset.clears (F t).reply ∧
    H.X.ev w = .own t (t,(T t).path.pos ((T t).seq.endPos+12)) 0
      (.acc ⟨stateWord t 3080,.write (.strong .release .gpu) 0⟩)

end Lachesis.TopkMask.History
