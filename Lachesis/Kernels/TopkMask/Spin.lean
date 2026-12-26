import Kernels.TopkMask.Code
import Kernels.TopkMask.Publish
import Proofs.Kit.Loops
import Proofs.Kit.Lines

/-! # A leader's wait (K234, K435, K571)

The signed comparison has the unsigned threshold meaning for every
ticket, including a ticket from a subsequent round. At each poll the
first test can be made with zero. On return the two registers it
changes are dead. -/

namespace Lachesis.TopkMask
open Flow Exec Classical

def poll (d : Nat) : Instr Nat :=
  .spin (.strong .acquire .gpu) (.sp .global) 4 d (.disp 35 64 0)
    [(.setp .lt 32 true, d+1, [.reg d, .reg (d-1)])] (d+1) true

theorem reached {n v : Nat} (hn : n < 2^31) (hv : v < 2^31) :
    (Cond.cmp .lt 32 true n true).eval (.num v) = some (decide (n ≤ v)) := by
  rw [Cond.eval_cmp]
  simp [Cmp.on, toInt_small hn, toInt_small hv, Cmp.test, ← decide_not]

section
variable {L : Type} {e : Env Nat L} {s z : State} {r : StepOut L}
  {d a n : Nat} {ls : List L}

theorem poll_step (hd : 0 < d) (ha : s.val e (.disp 35 64 0) = some a)
    (hl : e.bytes (.sp .global) 4 4 a = some ls) (ht : s.regs (d-1) = some n)
    (t : Told) (p : Pick) :
    (poll d).step e s t p =
      (do
        let c := Cond.cmp .lt 32 true n true
        guard (p.num 0 < 2^32 ∧ c.eval (.num (p.num 0)) = some false)
        let v := (t.own 1).loaded 4 (p.num 1)
        pure (⟨[[.acc ⟨ls, .read (.strong .acquire .gpu) (.test c) (t.own 0)⟩],
            [.acc ⟨ls, .read (.strong .acquire .gpu) (.wait c) (t.own 1)⟩]], []⟩,
          ((s.set d v).set (d+1) (AluOp.apply (.setp .lt 32 true) [v,n])).adv)) := by
  have diff : (Src.reg (d-1)).reg? ≠ some d := by simp [Src.reg?]; omega
  have ht' : s.val e (.reg (d-1)) = some n := ht
  simp only [poll, Instr.step, ha, hl, Cond.loop_cmp (by omega : d+1 ≠ d) diff,
    iter_cmp diff, ht', Option.map_some, Option.bind_some, Option.getD_some,
    Option.bind_eq_bind]

theorem poll_can (hd : 0 < d) (ha : s.val e (.disp 35 64 0) = some a)
    (hl : e.bytes (.sp .global) 4 4 a = some ls) (ht : s.regs (d-1) = some n)
    (hn : 0 < n) (hu : n < 2^31) : Can e s (poll d) := by
  refine ⟨.all, ⟨fun _ => 0, fun _ _ _ => none⟩, ?_⟩
  simp only [poll_step hd ha hl ht]
  simp [reached hu (by decide : 0 < 2^31), Nat.not_le.mpr hn]

theorem poll_did (hd : 0 < d) (ha : s.val e (.disp 35 64 0) = some a)
    (hl : e.bytes (.sp .global) 4 4 a = some ls) (ht : s.regs (d-1) = some n)
    (h : Took e s (poll d) r z) :
    ∃ x y v, let c := Cond.cmp .lt 32 true n true
             r = ⟨[[.acc ⟨ls, .read (.strong .acquire .gpu) (.test c) x⟩],
                  [.acc ⟨ls, .read (.strong .acquire .gpu) (.wait c) y⟩]], []⟩ ∧
             z = ((s.set d v).set (d+1) (AluOp.apply (.setp .lt 32 true) [v,n])).adv := by
  obtain ⟨t, p, took⟩ := h
  rw [poll_step hd ha hl ht] at took
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq,
    Prod.mk.injEq] at took
  obtain ⟨_, -, rfl, rfl⟩ := took
  exact ⟨_, _, _, rfl, rfl⟩

end

section
variable {I : Ids} {E : Type} {G : Exec I E} {A : Finset E} {fp : List I.Loc}
    {phase cta : E → Nat} {m : Nat} {r : E}

/-- A successful wait reads an increment reaching the target. -/
theorem Counter.answer (M : Counter G fp A) (h : G.Admitted)
    (hm : 3 * (m + 1) ≤ 318)
    (src : G.rv r = .num 0 ∨ ∃ b ∈ A, G.ReadsFrom b r ∧ G.rv r = G.wv b)
    (ok : (Cond.cmp .lt 32 true (3 * (m + 1)) true).eval (G.rv r) = some true) :
    ∃ b ∈ A, G.ReadsFrom b r ∧ 3 * (m + 1) ≤ G.rank A b + 1 := by
  have bound : 3 * (m + 1) < 2^31 := by omega
  rcases src with h0 | ⟨b, hb, hr, hv⟩
  · rw [h0, reached bound (by decide)] at ok
    have := of_decide_eq_true (Option.some.inj ok)
    omega
  have hu : G.rank A b + 1 < 2^31 := by
    have := MbWord.rank_lt_card hb h
    have := M.small
    omega
  rw [hv, M.increment h hb, reached bound hu] at ok
  have ge := of_decide_eq_true (Option.some.inj ok)
  exact ⟨b, hb, hr, ge⟩

/-- Every leader has announced this phase before the answering
increment, or issued that increment itself. -/
theorem Meetings.answered (M : Meetings G fp A phase cta) (h : G.Admitted)
    (hm : 3 * (m + 1) ≤ 318)
    (src : G.rv r = .num 0 ∨ ∃ b ∈ A, G.ReadsFrom b r ∧ G.rv r = G.wv b)
    (ok : (Cond.cmp .lt 32 true (3 * (m + 1)) true).eval (G.rv r) = some true) :
    ∃ b ∈ A, G.ReadsFrom b r ∧ 3 * (m + 1) ≤ G.rank A b + 1 ∧ ∀ c < 3,
      ∃ a ∈ A, phase a = m ∧ cta a = c ∧ (a = b ∨ G.co a b) := by
  obtain ⟨b, hb, hr, ge⟩ := M.toCounter.answer h hm src ok
  exact ⟨b, hb, hr, ge, M.covered h hb (M.increment h hb) ge⟩

end
#print axioms Lachesis.TopkMask.Counter.answer
end Lachesis.TopkMask
#print axioms Lachesis.TopkMask.Meetings.answered
