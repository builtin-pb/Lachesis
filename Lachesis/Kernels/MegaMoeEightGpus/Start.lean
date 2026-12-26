import Kernels.MegaMoeEightGpus.Rounds
import Kernels.MegaMoeEightGpus.Moves

/-! # What follows the opening comes after all of it -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C}

theorem opening_lines : ((List.range 279).all fun p => Nat.beq p 278 || (Warp.succs p (line p).1 (line p).2).all fun q => Nat.blt q 279) = true := by decide +kernel

namespace World

/-- A thread past line 279 left line 278 once. -/
theorem at241 {t : Thread k} : ∀ {i}, skip (env k t) ≤ i → i ≤ (W.runs t).length → 279 ≤ W.pc t i → ∃ j < i, skip (env k t) ≤ j ∧ W.pc t j = 278 := by
  have T := W.way t
  intro i
  induction i with
  | zero => intro hs _ h; have h0 := T.at_skip (by omega); rw [show skip (env k t) = 0 by omega] at h0; rw [show W.pc t 0 = 0 from h0] at h; omega
  | succ i ih =>
    intro hs hi h
    have hs : skip (env k t) ≤ i := by
      by_contra h0
      have := T.at_skip (by omega); rw [show skip (env k t) = i + 1 by omega] at this; rw [show W.pc t (i + 1) = 0 from this] at h; omega
    by_cases h1 : 279 ≤ W.pc t i
    · obtain ⟨j, h2, h3⟩ := ih hs (by omega) h1; exact ⟨j, by omega, h3⟩
    · refine ⟨i, by omega, hs, ?_⟩
      have h2 := List.all_eq_true.1 opening_lines _ (List.mem_range.2 (show W.pc t i < 279 by omega))
      rw [Bool.or_eq_true, Nat.beq_eq] at h2
      refine h2.resolve_right fun h3 => ?_
      rcases T.goes (i := i) (by omega) with h4 | ⟨h4, -⟩
      · exact T.stays (i := i) (by omega) (List.all_eq_true.1 firsts_stay _ (List.mem_range.2 (show W.pc t i < 279 by omega))) h4
      · have := List.all_eq_true.1 h3 _ h4
        rw [Nat.blt_eq] at this; change W.pc t (i + 1) < 279 at this; omega

theorem clu_own {e : W.E} {t : Thread k} {r : k.Th × Nat} {j : Nat} {x : Ev Loc} (h : W.H.ev e = .own t r j x) : W.H.cluOf e = (k.κ.val, ld t.1) := by
  obtain ⟨-, -, -, -, -, -, hc, -⟩ := id W.he
  unfold Exec.cluOf; rw [W.he.own_cta h, hc]
  change (k.κ.val, ((some k.κ.val).bind (k.S.launches[·]?)).elim t.1.val (·.ℓ.clusters.clu t.1)) = _
  rw [show (some k.κ.val).bind (k.S.launches[·]?) = some k.g from List.getElem?_eq_getElem k.κ.isLt]
  exact congrArg _ (W.set.clu (W.set.cta t))

/-- **Before a thread is past the opening, all threads of its pair have been at its last line but one.** -/
theorem dawned {t u : Thread k} {i j : Nat} {e : W.E} {y : Ev Loc} (he : W.H.ev e = .own t (t, i) j y) (h : 279 ≤ W.pc t i ∧ W.pc t i < 6503) (hu : ld u.1 = ld t.1) :
    ∃ (a b : W.E) (iu it : Nat) (v v' : Val), it < i ∧ W.pc u iu = 277 ∧ W.pc t it = 278 ∧ W.H.ev a = .own u (u, iu) 2 (.acc ⟨[k.own (.cround (ld t.1) 1)], .rmw (.strong (.relaxed, .release) .cluster) .rendezvousArrive none v⟩) ∧
      W.H.ev b = .own t (t, it) 2 (.acc ⟨[k.own (.cround (ld t.1) 1)], .read (.strong .acquire .cluster) (.wait (.reached 1024)) v'⟩) ∧ W.H.Before a b ∧ W.H.BasePath a b := by
  have hi : i < (W.runs t).length := by obtain ⟨i', n, rc, h1, h2, -⟩ := own_pos he; cases h1; exact (List.getElem?_eq_some_iff.1 h2).1
  have hp : W.Past t i := past_of he
  obtain ⟨it, hlt, hits, hpc⟩ := at241 ((W.way t).skip_le hi.le h.2) hi.le h.1
  have hr : (W.runs t)[it]? = some (W.runs t)[it] := List.getElem?_eq_getElem (by omega)
  have N := W.nx hr
  have hc : W.Clean t (it + 1) := (dawn_good (by omega) (hp.mono (by omega)) fun j hj hs => before242 (i := it) (by omega) (by rw [hpc]; decide) j (by omega) hs).1
  have hl : line (W.st t it).pc = (none, .cluWait) := (congrArg line hpc).trans rfl
  have hf := hc (Nat.lt_succ_self it) hr (by rw [show line (W.pc t it) = _ from hl]; rfl)
  have hv : Valid (env k t) (W.st t it) (W.runs t)[it] (W.st t (it + 1)) := by
    rcases N.next with h1 | h1
    · exact h1
    · rw [h1.fail] at hf; cases hf
  obtain ⟨x, told, pick, rest, so, ok, h1, h2⟩ := own_step N hv (by rw [hl]; rfl)
  have hclu : (W.st t it).clu = 3 := by
    have h3 := clu_at (W := W) (t := t) (i := it) (by omega) fun h => hc (by omega)
    have h4 := (W.way t).pot clu_pot (i := it) (by omega) (by rw [show (W.st t it).pc = 278 from hpc]; decide) (a := 3) (by rw [show (W.st t it).pc = 278 from hpc]; decide)
    omega
  rcases h2 with ⟨_, _, _, _, _, h2, -⟩ | ⟨_, h2, -⟩ | ⟨-, -, h2⟩
  · rw [hl] at h2; cases h2
  · rw [hl] at h2; cases h2
  rw [hclu, W.set.cluSize, show (env k t).round (3 / 2) = k.own (.cround (ld t.1) 1) by rw [env_round, W.set.clu (W.set.cta t)]] at h2
  have h3 : ((W.runs t)[it].own[2]?).bind (·[0]?) = some (Ev.acc ⟨[k.own (.cround (ld t.1) 1)], .read (.strong .acquire .cluster) (.wait (.reached 1024)) (told.own 2)⟩) := by
    rcases meet_two h1 with ⟨l2, -, h3⟩ | h3
    · rw [h3, h2]; rfl
    · exfalso; rw [fails_iff, h3] at hf; exact hf [.fail] (by simp) (by simp)
  obtain ⟨b, hb⟩ := hp it hlt ((own_of hr).2 h3)
  obtain ⟨a, iu, sm, v', ha, hbf, hsy⟩ := round_all hb hu
  obtain ⟨iu', rc', h4, -, -, -, -, ⟨h5, -⟩ | ⟨-, h5, rfl⟩, -⟩ := round_arr ha
  · cases h5
  cases h4
  refine ⟨a, b, iu, it, v', _, hlt, h5, hpc, ha, hb, hbf, ?_⟩
  refine (hsy (by simp [Exec.rel, Exec.acc?, ha, Op.rel]) (by simp [Exec.acq, Exec.acc?, hb, Op.acq]) (.of_acc ha hb (.inr ⟨?_, ?_⟩))).base (not_restrictedFence_acc ha) (not_restrictedFence_acc hb)
  · simp [ScopeIncludes, scope?, acc?, ha, Op.scope?, clu_own ha, clu_own hb, hu]
  · simp [ScopeIncludes, scope?, acc?, hb, Op.scope?, clu_own ha, clu_own hb, hu]
end World
end Lachesis.MegaMoeEightGpus
