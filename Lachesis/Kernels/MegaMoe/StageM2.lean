import Kernels.MegaMoe.LackR9
import Kernels.MegaMoe.Life
import Kernels.MegaMoe.JobsN1

/-! # What the rings of the matrix work bring to a block falls into its life

An arrival at the word of a pair's first block is its thread's own; the matrix unit's signals to the second are waited for there: a stage's by the tokens' loader five steps on, an accumulator's by the epilogue in the round. -/

namespace Lachesis.Exec.Ring2
open Plan (Reading)

variable {I : Ids} [I.One] {E W : Type} {G : Exec I E} {P : Plan W E} {w : W} {a e z : E}

/-- As `Ring.Plan.Word.guarded`. -/
theorem Plan.Word.guarded (hw : P.Word G w z) (H : P.Rules G) (h : G.Admitted) {l : I.Loc} {done : Prop} (hz : ∃ t r k fp c, G.ev z = .own t r k (.acc ⟨fp, .fresh c⟩)) (hl : G.In z l) (hn : (P.mode w 0).named = false)
    (uses : ∀ {e}, ¬G.IsInit e → G.IsMemOp e → G.In e l → e = z ∨ G.Reads e ∧ G.obj e ∧ G.SameFp e z ∧
      (G.Writes e ∨ (∃ c, Acquire G e (.parity c)) ∨ ∃ t r k fp sem odd v, G.ev e = .own t r k (.acc ⟨fp, .read sem (.test (.parity odd)) v⟩)))
    (init : ∀ {w}, G.IsInit w → G.In w l → (G.wv w).obj = false) (sp : G.space l ≠ .local) (life : done → ∀ {e}, G.Remote e l → G.InLifetime (G.home l) e) : G.Protected l done := by
  have zi : ¬G.IsInit z := by obtain ⟨_, _, _, _, _, hz⟩ := hz; exact not_init_own hz
  have arr {e} (hi : ¬G.IsInit e) (hwr : G.Writes e) (he : G.In e l) : e = z ∨ P.Arr w e := by
    rcases hw.cover e hwr ⟨l, he, hl⟩ (H.earlier h e) with ⟨h1, -⟩ | h1
    · exact (hi h1).elim
    · exact h1
  have first {b} (hb : ¬G.IsInit b) (hm : G.IsMemOp b) (hbl : G.In b l) (hne : b ≠ z) : G.Cause z b := by
    obtain ⟨h1, h2, h3, -⟩ := (uses hb hm hbl).resolve_left hne
    exact (hw.first b h1 (.inl h2) h3 hb).resolve_left zi
  refine ⟨fun {a b} hne hwr hm hi hi' ha hb _ => ?_, ?_, ?_, ?_, fun _ _ _ _ _ _ => sp, life, ?_⟩
  · by_cases ea : a = z
    · subst ea; exact .inr (.inl (first hi' hm hb (Ne.symm hne)))
    by_cases eb : b = z
    · subst eb; exact .inr (.inr (.inl (first hi (.inr hwr) ha hne)))
    obtain ⟨-, h2, h3, -⟩ := (uses hi (.inr hwr) ha).resolve_left ea
    obtain ⟨-, g2, g3, -⟩ := (uses hi' hm hb).resolve_left eb
    exact .inl (.inr ⟨h2, g2, fun l => (h3 l).trans (g3 l).symm⟩)
  · intro r _ hr hi ho hrl _ _
    rcases uses hi (.inl hr) hrl with rfl | ⟨-, h2, -⟩
    · exact (hw.fresh hr).elim
    · rw [h2] at ho; cases ho
  · intro _ e hi hm he op hop
    rcases uses hi hm he with rfl | ⟨h1, h2, h3, h4 | ⟨c, h4⟩ | ⟨_, _, _, _, _, _, _, h4⟩⟩
    · obtain ⟨_, _, _, _, _, hz⟩ := hz
      simp only [acc?, hz, Option.mem_def, Option.some.injEq] at hop
      subst hop; rfl
    · rcases arr hi h4 he with rfl | ⟨m, p, ha⟩
      · exact (hw.fresh h1).elim
      · exact ((H.good h e).arr ha).defined op hop
    · exact (h4.returns h).defined op hop
    · exact H.test_defined h hw hn h3 h4 op hop
  · intro a b hco _ ho hb hi ha hbl
    rcases uses hi (.inr hb.1) hbl with rfl | ⟨h1, -⟩
    · by_cases hai : G.IsInit a
      · rw [init hai ha] at ho; cases ho
      rcases arr hai (h.wf.co_wf _ _ hco).1 ha with rfl | h1
      · exact h.wf.co_irrefl _ hco
      · exact h.co_cycle hco (hw.init_co H h h1)
    · exact hb.2 h1
  · intro _ _ a hwr hi ha _
    rcases arr hi hwr ha with rfl | ⟨m, p, h1⟩
    · obtain ⟨_, _, _, _, _, hz⟩ := hz
      simp only [wv, hz, acc?, Option.some.injEq]; rfl
    · obtain ⟨n, T, hh⟩ := ((H.good h a).arr h1).history
      rw [hh.value]
      cases P.mode w n <;> rfl
end Lachesis.Exec.Ring2

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World Exec.Ring2

set_option maxRecDepth 100000

/-- The lines at which the relay and the epilogue arrive at the first block's words. -/
def ringFs : List Nat := [2485, 2512, 2539, 2566] ++ backL
theorem ringFs_text : ∀ p ∈ ringFs, 120 ≤ p ∧ p < 5406 ∧ p ∉ barLs 9 ∧ within [(5923, 5924), (1920, 1921), (2347, 2348), (2730, 2731)] p = false ∧ within [(5407, 5924)] p = false := by decide +kernel
theorem end_preds : (∀ r < 2, predR (2 * 4 + r) 5923 = [5922]) ∧ 5922 ∉ stLs 4 0 ∧ (∀ w < 16, 8 ≤ w → ∀ r < 2, tab [(0, 248, 0), (1170, 1177, 0), (1184, 1189, 0), (2731, 2738, 0), (2739, 2919, 0), (2919, 2941, 1), (2941, 5395, 0)] (exitOf w r).2.1 = some 1) := by decide +kernel

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C}

namespace World
/-- What the relay and the epilogue tell the pair's first block is before the farewell. -/
theorem fore_ring {v : Thread k} (hc : Con v) {r : Nat} (hr : r < (W.runs v).length) (hp : W.Past v r) (h : W.pc v r ∈ ringFs) : Fore W v r := by
  have T := W.way v
  obtain ⟨-, h2, h3, h4, h5⟩ := ringFs_text _ h
  have hcv := hc.1
  unfold Fore
  rw [ite_eq_right (by omega)]
  by_cases h8 : wp v < 8
  · rw [ite_eq_left h8]
    refine ⟨?_, h3⟩
    by_contra h1
    obtain ⟨m', hm'⟩ := Nat.exists_eq_succ_of_ne_zero h1
    obtain ⟨j', j1, j2, -⟩ := cntL_last hm'
    have h2 := List.all_eq_true.1 con_bars _ j2
    rw [Bool.and_eq_true, ble_dec, decide_eq_true_eq] at h2
    have h3 := List.all_eq_true.1 h2.2 (2 * wp v + rk v) (List.mem_range.2 (by have := W.wp_lt v; have := rk_lt v; omega))
    rw [show (W.st v j').pc = W.pc v j' from rfl, role (show j' < _ by omega) (hp.mono (by omega)) h2.1, show (2 * wp v + rk v) / 2 = wp v by have := rk_lt v; omega] at h3
    simp only [Bool.not_true, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq, ble_dec, decide_eq_true_eq] at h3
    have h6 := T.inside fore_text.1 j1 hr.le (T.pc_lt hr) (by change W.pc v j' ∈ _; simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) (never (by omega) hr.le (T.pc_lt (by omega)) (T.pc_lt hr))
    exact Bool.false_ne_true (h4.symm.trans h6)
  · rw [ite_eq_right h8]
    refine ⟨?_, by omega⟩
    by_contra h1
    obtain ⟨m', hm'⟩ := Nat.exists_eq_succ_of_ne_zero h1
    obtain ⟨j', j1, j2, -⟩ := T.last_visit hm'
    have h6 := T.inside fore_text.2 j1 hr.le (T.pc_lt hr) (by rw [j2]; simp) (never (by omega) hr.le (T.pc_lt (by omega)) (T.pc_lt hr))
    exact Bool.false_ne_true (h5.symm.trans h6)


/-- An update's thread is of the block that it acts for. -/
theorem hit_origin {t : Thread k} {i c o : Nat} {u : Upd} {a i0 : W.E} (h : Hit W t i c o u a i0) : W.H.originCta a = t.1.val := by
  obtain ⟨j, y, hroot⟩ := h.root
  rcases h.upd with ⟨rfl, _, _, _, h2, -⟩ | ⟨v, h2⟩
  · unfold Exec.originCta; rw [h2]; exact cta_own h2
  · unfold Exec.originCta; rw [h2]; exact cta_own hroot

variable (hx : (k.prog d).Executes W.runs W.H) (hd : (k.prog d).Complete W.runs)
include hx

include hd in
/-- In a run that ended each thread has exited at line 5923. -/
theorem ended_at (v : Thread k) : ∃ (z : W.E) (m : Nat), m < (W.runs v).length ∧ W.Past v m ∧ W.H.ev z = .own v (v, m) 0 .exit ∧ W.pc v m = 5923 := by
  obtain ⟨z, m, hm, hz, -⟩ := W.exits told_all_right hx hd v
  have hp : ∀ i, W.Past v i := fun i j _ => W.done_of hx v j
  obtain ⟨m', n, rc, h1, hr, h2⟩ := own_pos hz
  cases h1
  obtain ⟨st, h3, h4⟩ := Option.bind_eq_some_iff.1 h2
  have h5 := ((valid_of_ev hz (by simp) hr).rare h3).1 (List.mem_of_getElem? h4)
  unfold Exited at h5
  rw [List.getElem?_eq_none_iff, W.set.length v] at h5
  have hl : W.pc v (W.runs v).length = len := by
    rw [← hm]
    refine ((W.tape v).inv (show m + 1 ≤ _ by omega)).1.resolve_right fun h => ?_
    obtain ⟨⟨f, stop, h, -⟩, -⟩ := h
    obtain ⟨-, -, -, h, -⟩ := scan_cases h; omega
  obtain ⟨m1, h7, h8, -⟩ := (W.way v).last_visit (K := 5923) (i := (W.runs v).length) (n := cnt (W.st v) 5923 (W.runs v).length - 1) (by have := left_by told_all_right (hp _) hl; omega)
  have h9 : m1 = m := by
    have h11 := ((W.way v).nx h7).ended (.inl ((congrArg line h8).trans outs.2.2.2.2))
    by_contra hne
    exact absurd ((W.way v).pc_lt (i := m1 + 1) (by omega)) (by omega)
  subst h9
  exact ⟨z, _, h7, hp _, hz, h8⟩

/-- **What a wait of block `c` has heard falls into the block's life**, for the wait's thread exits after it. -/
theorem life_heard {t v : Thread k} {i j jq jw m : Nat} {y : Ev Loc} {a e0 q z : W.E} {l : List Loc} {sm : Strength Rd} {cd : Cond} {x : Val} (h0 : W.H.ev e0 = .own t (t, i) j y) (h120 : 120 ≤ W.pc t i) (hl : ld v.1 = ld t.1) (h : a = e0 ∨ W.H.issueOf a = some e0)
    (hq : W.H.ev q = .own v (v, jq) jw (.acc ⟨l, .read sm (.wait cd) x⟩)) (hb : W.H.Before a q) (hz : W.H.ev z = .own v (v, m) 0 .exit) (hlt : jq < m) : W.H.InLifetime v.1.val a := by
  obtain ⟨o, o1, o2, o3⟩ := born h0 h120 (W.set.cta v) hl
  refine ⟨⟨o, o1, o2, .inr ?_⟩, z, ⟨_, _, _, hz⟩, cta_own hz, .inr (hb.tail (.inl (.inl ⟨.inl (by simp [Exec.blocks, Exec.acc?, hq, Op.blocks]), po hq hz (.inl hlt), .inr ⟨.inr (.inr (.inr ⟨_, _, _, hz⟩)), .inr (.inl ?_)⟩⟩)))⟩
  · rcases h with rfl | h
    · exact o3
    · exact o3.tail (.inl (.inr (.inl h)))
  · rintro ⟨h1, -⟩; simp [Exec.Writes, Exec.acc?, hz] at h1
end World
end Lachesis.MegaMoe
