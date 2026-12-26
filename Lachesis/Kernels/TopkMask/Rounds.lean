import Kernels.TopkMask.Decision
import Kernels.TopkMask.Entry
import Kernels.TopkMask.Handoff
import Kernels.TopkMask.LaneMask
import Kernels.TopkMask.RadixDigits
import Kernels.TopkMask.RangeCopy
import Kernels.TopkMask.RangePrologue
import Kernels.TopkMask.RangeStage
import Kernels.TopkMask.Setup

/-! # A complete thread of the decoded program

There are two changing register values at the head of the outer loop.
The next row number advances once. A copy spends one phase of the
counter, a radix selection five. The branch depends on the actual
reply to the k load, with no hypothesis on what that reply contains. -/

namespace Lachesis.TopkMask.Rounds
open Front Flow
variable {S : Launches} {t : S.Thread} {state i phase r m n : Nat}

def select (t : S.Thread) (i phase r k : Nat) (tail : Nat → Route) : Route :=
  if k % 2^32 < vocab S.launches[t.1].ℓ then
    Stage.script t r <| Setup.script t k phase <| Radix.digits t i phase 0 4 <|
      Lane.maskPass t r (tail (phase+5))
  else Copy.script t r (Copy.handoff t i phase (tail (phase+1)))

noncomputable def body (t : S.Thread) (i phase r : Nat) (tail : Nat → Route) : Route :=
  Entry.param t 72 3 <| Script.ask 78 fun m v p =>
    let x := v.own 0
    (kRecord t r x, m, select t i phase r (x.loaded 4 (p.num 0)) tail)

noncomputable def loop (t : S.Thread) : Nat → Nat → Nat → Route
  | 0, _, phase => Reset.finish t phase
  | a+1, i, phase =>
    let l := S.launches[t.1].ℓ
    let r := row l (t.2.1.val/3) i
    if r < rows l then body t i phase r (loop t a (i+1)) else Reset.finish t phase

noncomputable def script (t : S.Thread) : Route :=
  Entry.start t (loop t (rounds S.launches[t.1].ℓ) 0 0)

local notation "Walk" => Go (S.prog.env t) (fun _ _ => True)
  (Script.plan (A := Nat) (S.prog.env t) (Entry.refused t)) (fun _ => True)

theorem body_go (H : History S) (hc : Call state t.1.val S.launches[t.1])
    (hr : r < rows S.launches[t.1].ℓ) (hi : i < 21) (hs : phase ≤ 100)
    {tail : Nat → Route}
    (next : ∀ p, p ≤ phase+5 → ∀ b, Walk n 752 b (rowRegs t state i p) (tail p)) :
    Walk (n+5362) 72 m ((71,r)::rowRegs t state i phase) (body t i phase r tail) := by
  refine H.param72 (Entry.edge t 72 3 _) ?_
  refine H.limit hr rfl rfl ?_
  intro v pick
  let x := v.loaded 4 pick
  refine ⟨some 78, select t i phase r x tail,
    Script.asked { Told.all with own := fun _ => v } { Pick.all with num := fun _ => pick } rfl, ?_⟩
  refine H.choose (x := x) rfl rfl ?_ ?_
  · intro lt
    rw [select, ite_eq_left lt]
    have go := Lane.mask_go (m := m+104) H t (tail (phase+5)) hr hs
      (next (phase+5) (by omega) (m+111))
    have digits := Radix.digits_go (m := m+4) (n := n+815) H hc hi (by omega) go
    have init := Setup.go (k := x) (m := m) H hc hs digits
    exact Go.sel (by repeat' first | exact trivial | refine ⟨rfl, ?_⟩) (Stage.go H hr init)
  · intro ge
    rw [select, ite_eq_right (Nat.not_lt.mpr ge)]
    have after := Copy.handoff_go (m := m) H hc hi hs (next (phase+1) (by omega) (m+2))
    exact Go.sel (by repeat' first | exact trivial | refine ⟨rfl, ?_⟩)
      ((Copy.go H hr after).mono (by omega))

/-- One induction on the remaining rounds, including a group with no
row in the last round. The bound permits either path independently. -/
theorem loop_go (H : History S) (hc : Call state t.1.val S.launches[t.1])
    (a : Nat) (left : i + a = rounds S.launches[t.1].ℓ) (hp : phase ≤ 5*i) :
    Walk (35 + 5368*a) (if a = 0 then 755 else 69) m (rowRegs t state i phase)
      (loop t a i phase) := by
  have hr := hc.rounds_bounds.2.2
  induction a generalizing m i phase with
  | zero =>
    have hs : phase ≤ 105 := by omega
    exact H.to_reset hs (Reset.finish_go H hc hs)
  | succ a ih =>
    have hi : i < rounds S.launches[t.1].ℓ := by omega
    let N := 35 + 5368*a
    rw [show 35 + 5368*(a+1) = N + 5368 by omega, ite_eq_right (Nat.succ_ne_zero a)]
    refine H.row_test (n := N+5365) hc hi ?_ ?_
    · intro live
      rw [loop]
      dsimp only
      rw [ite_eq_left live]
      refine body_go (n := N+3) H hc live (by omega) (by omega) ?_
      intro p h b
      have go := ih (m := b) (i := i+1) (phase := p) (by omega) (by omega)
      refine H.row_next hc hi ?_ ?_
      · intro more
        rwa [ite_eq_right (show a ≠ 0 by omega)] at go
      · intro endRow
        rwa [ite_eq_left (show a = 0 by omega)] at go
    · intro done
      rw [loop]
      dsimp only
      rw [ite_eq_right (Nat.not_lt.mpr done)]
      have hs : phase ≤ 105 := by omega
      exact (H.to_reset hs (Reset.finish_go H hc hs)).mono (by omega)

/-- An explicit finite bound on all simulated instructions of a thread. -/
def budget := 35 + 5368*21 + 61 + 10

theorem simulate (H : History S) (t : S.Thread) :
    Sim (S.prog.env t) (fun _ _ => True) (Script.plan (S.prog.env t) (Entry.refused t))
      budget (S.prog.env t).start (script t) := by
  obtain ⟨state,hc⟩ := H.call t.1
  obtain ⟨_,pos,bound⟩ := hc.rounds_bounds
  have go := loop_go (phase := 0) (i := 0) (m := 0) H hc (rounds S.launches[t.1].ℓ)
    (Nat.zero_add _) (by decide)
  rw [ite_eq_right (Nat.ne_of_gt pos)] at go
  exact (Entry.go H (H.prologue hc go)).mono (by unfold budget; omega)

end Lachesis.TopkMask.Rounds
#print axioms Lachesis.TopkMask.Rounds.simulate
