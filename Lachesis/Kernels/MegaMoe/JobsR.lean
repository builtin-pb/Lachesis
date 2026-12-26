import Kernels.MegaMoe.Jobs9
import Kernels.MegaMoe.Told

/-! # How many rounds there are

A scheduler goes on to a round only from one that had a task, each task has its own ticket, and there are 2,816 tasks at most; a lane that waits for tasks begins a round only when it has heard the scheduler's. -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World Iv

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C}

/-- A bound of the rounds of any thread, in any world. -/
def maxRounds : Nat := 2818

namespace World
theorem sched_rounds {t : Thread k} {i : Nat} (hi : i ≤ (W.runs t).length) (hp : W.Past t i) : cnt (W.st t) 1270 i ≤ 2817 := by
  classical
  obtain ⟨G, hG, hG', -⟩ := few_draws W.told_lanes
  let R : Nat → W.E → Prop := fun m e => ∃ w i0 p x, W.Tix w i0 p e x ∧ cnt (W.st w) 1270 i0 = m
  have h1 : (Finset.Ico 1 (cnt (W.st t) 1270 i)).card ≤ G.card := by
    refine Finset.card_le_card_of_forall_subsingleton R (fun m hm => ?_) fun e _ m hm n hn => ?_
    · obtain ⟨h1, h2⟩ := Finset.mem_Ico.1 hm
      obtain ⟨J, s, g, T, j1, -, j3, j4, hW⟩ := closed_round W.told_lanes hi hp h1 h2
      obtain ⟨K, q, vv, b, w, j, f, y, hx, Y, -, -, y1, y2⟩ := won_tix (j1.le.trans hi) j3 hW
      exact ⟨f, (hG f).2 ⟨K, q, s, vv, b, w, j, y, hx, Y, by rw [y2]; exact hW.2.2.1⟩, w, j, q, y, Y, y1.trans j4⟩
    · obtain ⟨-, w, j, q, y, Y, a⟩ := hm
      obtain ⟨-, w', j', q', y', Y', a'⟩ := hn
      obtain ⟨rfl, rfl, -, -⟩ := same_tix Y Y'
      rw [← a, a']
  rw [Nat.card_Ico] at h1
  omega

/-- A lane that is past the wait of a round has heard the scheduler in it. -/
theorem heard_round {t : Thread k} (hc : Con t) {i n h : Nat} (hi : i ≤ (W.runs t).length) (hp : W.Past t i) (hn : n < rnd W t i) (hh : h < 2) :
    ∃ (u : Thread k) (iu : Nat), W.Past u iu ∧ iu < (W.runs u).length ∧ ld u.1 + ln u = t.1.val ∧ u.1.val = ld t.1 ∧ wp u = 7 ∧ cnt (W.st u) 1270 iu = n + 1 ∧ fillS (W.pc u iu) = true ∧ half (W.pc u iu) = h := by
  have T := W.way t
  obtain ⟨jq, h1, h2, h3⟩ := T.nth hn
  have h2 : W.pc t jq = (lp t).K := h2
  have h3 : rnd W t jq = n := h3
  have hjl : jq < (W.runs t).length := by omega
  have o := lp1 t
  have p := lp2 t
  obtain ⟨x, a, q, p0, hint, hl, hq⟩ := p.lK
  obtain ⟨hK, -⟩ := p.low
  have hv : Valid (env k d t) (W.st t jq) (W.runs t)[jq] (W.st t (jq + 1)) := by
    have N := W.nx (List.getElem?_eq_getElem hjl)
    obtain ⟨s1, s2, -⟩ := o.slot (p := (lp t).K) ⟨p.pK.1, p.pK.2.1, p.pK.2.2.1⟩ (by rw [p.pK.2.2.2, ite_eq_right (lt_irrefl _)]) hjl h2
    rw [ite_eq_right (lt_irrefl _), Nat.sub_zero] at s1 s2
    have hs := p.site
    unfold lpOk at hs
    rw [Bool.and_eq_true, hl] at hs
    have e1 := val hjl (hp.mono h1.le) h2 hK _ _ hs.1 (fun h => by rw [h _ (List.mem_singleton.2 rfl)])
    have e2 := val hjl (hp.mono h1.le) h2 hK _ _ hq (fun h => h _ (List.mem_singleton.2 rfl))
    have hx : p0 = x := by
      have := lp_ok t (fun L => match (line L.K).2 with | .waitLoop _ _ x _ _ _ _ p0 _ _ => p0 = x | _ => False) ⟨rfl, rfl, rfl, rfl, rfl⟩
      rw [hl] at this; exact this
    subst hx
    refine N.wait_valid ((congrArg line h2).trans hl) (l := mb t.1 (205904 + 8 * (rnd W t jq % 2))) e1 ?_ e2
    rw [s1]
    exact mb_own W.set t (by unfold smBytes; omega) (by omega)
  obtain ⟨u0, u1, hrc⟩ := cons_wait hjl h2 (hp.mono h1.le) (List.getElem?_eq_getElem hjl) hv
  obtain ⟨q', hq'⟩ := hp jq h1 ((own_of (List.getElem?_eq_getElem hjl)).2 (by rw [hrc]; rfl) : ownAt W.runs t jq 1 0 = some _)
  rw [h3] at hq'
  obtain ⟨u, iu, _, _, _, g1, g2, g3, -, g4, g5, g6, g7, g8, -⟩ := heard_fill (wait_fill.2 ⟨Nat.mod_lt _ (by decide), t, jq, n, _, hjl, rfl, rfl, hc, h2, h3, rfl, (by
    rw [hq', show (n / 2 % 2 == 1) = ((n / 2 + 1) % 2 == 0) by rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]; omega])⟩) (Nat.lt_succ_self (n / 2)) hh
  exact ⟨u, iu, g1, g2, g3, g4, g5, by omega, g7, g8⟩

/-- **The rounds are bounded**, the scheduler's and those of the lanes that hear of tasks. -/
theorem rounds_bound {t : Thread k} {i : Nat} (hi : i ≤ (W.runs t).length) (hp : W.Past t i) : cnt (W.st t) 1270 i ≤ maxRounds ∧ (Con t → rnd W t i ≤ maxRounds) := by
  refine ⟨(sched_rounds hi hp).trans (by decide), fun hc => ?_⟩
  by_contra h
  obtain ⟨u, iu, h1, h2, -, -, -, h3, -⟩ := heard_round hc (n := 2817) (h := 0) hi hp (by unfold maxRounds at h; omega) (by decide)
  have := sched_rounds h2.le h1
  omega
end World
end Lachesis.MegaMoe
#print axioms Lachesis.MegaMoe.World.rounds_bound
