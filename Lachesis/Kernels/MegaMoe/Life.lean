import Kernels.MegaMoe.CellsA
import Kernels.MegaMoe.Farewell
import Kernels.MegaMoe.Places5
import Kernels.MegaMoe.GateT

/-! # What a pair's block sees of the other falls into its life

In a run that ended, each block's first warp exits behind the blocks' farewell, so after all that anybody does before it; and each block of a pair has begun before the other is past the opening. -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C}

theorem exit_preds : ∀ r < 2, ∀ p ∈ predR r 5923, tab dayT p = some 2 ∧ p ∉ barLs 1 := by decide +kernel

namespace World
/-- A block's first warp exits behind the farewell. -/
theorem exit_aft {u : Thread k} (hw : wp u = 0) {m : Nat} (hm : m < (W.runs u).length) (hp : W.Past u m) (hpc : W.pc u m = 5923) : Aft W u m := by
  obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := by
    cases m with
    | zero => exact absurd ((W.way u).pc0.symm.trans hpc) (by decide)
    | succ m => exact ⟨m, rfl⟩
  have h1 := came_role (t := u) (i := m) (by omega) hp (by rw [hpc]; decide)
  rw [hw, hpc, Nat.mul_zero, Nat.zero_add] at h1
  obtain ⟨h2, h3⟩ := exit_preds _ (rk_lt u) _ h1
  have h4 := day (by omega) (hp.mono (Nat.le_succ m)) (by omega) h2
  refine .inl ⟨by omega, ?_⟩
  simp only [cntL]
  rw [ite_eq_right (show (W.st u m).pc ∉ barLs 1 from h3)]
  omega

/-- In a run that ended a block's first warp has exited behind the farewell. -/
theorem last_exit (R : ∀ W : World k d C, Totals W (rowsOf C (rows k))) (hx : (k.prog d).Executes W.runs W.H) (hd : (k.prog d).Complete W.runs) {u : Thread k} (u2 : wp u = 0) : ∃ (z : W.E) (m : Nat), W.H.ev z = .own u (u, m) 0 .exit ∧ Aft W u m := by
  obtain ⟨z, m, hm, hz, -⟩ := W.exits R hx hd u
  have hp : ∀ i, W.Past u i := fun i j _ => W.done_of hx u j
  -- the exit is at line 5923
  obtain ⟨m', n, rc, h1, hr, h2⟩ := own_pos hz
  cases h1
  obtain ⟨st, h3, h4⟩ := Option.bind_eq_some_iff.1 h2
  have h5 := ((valid_of_ev hz (by simp) hr).rare h3).1 (List.mem_of_getElem? h4)
  unfold Exited at h5
  rw [List.getElem?_eq_none_iff, W.set.length u] at h5
  have hl : W.pc u (W.runs u).length = len := by
    rw [← hm]
    refine ((W.tape u).inv (show m + 1 ≤ _ by omega)).1.resolve_right fun h => ?_
    obtain ⟨⟨f, stop, h, -⟩, -⟩ := h
    obtain ⟨-, -, -, h, -⟩ := scan_cases h; omega
  have h6 := left_by R (hp _) hl
  obtain ⟨m1, h7, h8, -⟩ := (W.way u).last_visit (K := 5923) (i := (W.runs u).length) (n := cnt (W.st u) 5923 (W.runs u).length - 1) (by omega)
  have h9 : m1 = m := by
    have h10 : line (W.st u m1).pc = (none, .exit) := (congrArg line h8).trans outs.2.2.2.2
    have h11 := ((W.way u).nx h7).ended (.inl h10)
    by_contra hne
    exact absurd ((W.way u).pc_lt (i := m1 + 1) (by omega)) (by omega)
  subst h9
  exact ⟨z, _, hz, exit_aft u2 h7 (hp _) h8⟩

/-- **In a run that ended every block has an exit after all that anybody did before the farewell.** -/
theorem ends (hx : (k.prog d).Executes W.runs W.H) (hd : (k.prog d).Complete W.runs) {e : W.E} {v : Thread k} {i j : Nat} {y : Ev Loc} (he : W.H.ev e = .own v (v, i) j y) (hF : Fore W v i) (c1 : W.H.tcgen05 e = false) (R : ∀ W : World k d C, Totals W (rowsOf C (rows k))) {c : Nat} (hc : c < 148) :
    ∃ z, W.H.IsExit z ∧ W.H.ctaOf z = c ∧ W.H.BasePath e z := by
  obtain ⟨u, u1, u2, -⟩ := W.thread c 0 0 hc (by decide) (by decide)
  obtain ⟨z, m, hz, ha⟩ := last_exit R hx hd u2
  exact ⟨z, ⟨_, _, _, hz⟩, by rw [cta_own hz, u1], grid_cross he hz hF ha c1 (by simp [Exec.tcgen05, hz])⟩

/-- **What falls into the life of a pair's block**: whatever a thread past the opening did itself or has started, if somebody has heard it, or did it, before the farewell. -/
theorem lives (hx : (k.prog d).Executes W.runs W.H) (hd : (k.prog d).Complete W.runs) (R : ∀ W : World k d C, Totals W (rowsOf C (rows k))) {c : Nat} (hc : c < 148)
    {e e0 : W.E} {t : Thread k} {i j : Nat} {y : Ev Loc} (h0 : W.H.ev e0 = .own t (t, i) j y) (h1 : 120 ≤ W.pc t i) (hl : ld c = ld t.1) (h : e = e0 ∨ W.H.issueOf e = some e0)
    {q : W.E} {v : Thread k} {i' j' : Nat} {y' : Ev Loc} (hq : W.H.ev q = .own v (v, i') j' y') (hF : Fore W v i') (c1 : W.H.tcgen05 q = false) (hs : e = q ∨ W.H.BaseCause e q) : W.H.InLifetime c e := by
  obtain ⟨o, o1, o2, o3⟩ := born h0 h1 hc hl
  obtain ⟨z, z1, z2, z3⟩ := ends hx hd hq hF c1 R hc
  refine ⟨⟨o, o1, o2, .inr ?_⟩, z, z1, z2, .inl ?_⟩
  · rcases h with rfl | h
    · exact o3
    · exact o3.tail (.inl (.inr (.inl h)))
  · rcases hs with rfl | h
    · exact z3.reach
    · exact h.path z3
end World
end Lachesis.MegaMoe
#print axioms Lachesis.MegaMoe.World.lives
