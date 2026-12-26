import Kernels.MegaMoe.JobsN1
import Kernels.MegaMoe.JobsT
import Kernels.MegaMoe.Life
import Kernels.MegaMoe.OwnBar
import Kernels.MegaMoe.Jobs
import Kernels.MegaMoe.Places
import Kernels.MegaMoe.Rooms

/-! # The tasks' words and their barriers are safe -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World Exec.Ring

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C} {N : Nat → Nat}

def conLs : List Nat := taskLd ++ [1388, 1696, 2081, 2458, 2946] ++ [1377, 1686, 2066, 2444, 2918]
theorem con_text : (∀ p ∈ conLs, 120 ≤ p ∧ p < 5406 ∧ p ∉ barLs 9 ∧ within [(5923, 5924), (1920, 1921), (2347, 2348), (2730, 2731)] p = false ∧ within [(5407, 5924)] p = false) ∧ onceOk len [2711] [(2712, 2731), (5923, 5924)] = true := by decide +kernel

namespace World
/-- What a lane does in the rounds of its tasks is before the farewell. -/
theorem fore_con {v : Thread k} (hc : Con v) {r : Nat} (hr : r < (W.runs v).length) (hp : W.Past v r) (h : W.pc v r ∈ conLs) : Fore W v r := by
  have T := W.way v
  obtain ⟨-, h2, h3, h4, h5⟩ := con_text.1 _ h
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

theorem con_K {v : Thread k} (hc : Con v) : (lp v).K ∈ conLs ∧ (lp v).A ∈ conLs := lp_ok v (fun L => L.K ∈ conLs ∧ L.A ∈ conLs) (by decide)

/-- The round of the end's letter is a scheduler's last. -/
theorem end_last {u : Thread k} {i j : Nat} (hi : i < (W.runs u).length) (h : W.pc u i = 2711) (hj : j < (W.runs u).length) : cnt (W.st u) 1270 j ≤ cnt (W.st u) 1270 i := by
  have T := W.way u
  rcases Nat.lt_or_ge i j with h1 | h1
  swap
  · exact T.cnt_mono h1
  refine (cnt_same h1.le fun m m1 m2 => ?_).le
  rcases Nat.lt_or_eq_of_le m1 with h3 | h3
  · have h4 := T.inside con_text.2 h3 (show m ≤ _ by omega) (T.pc_lt (by omega)) (by rw [show (W.st u i).pc = 2711 from h]; simp) (never hi.le (by omega) (T.pc_lt hi) (T.pc_lt (by omega)))
    intro h5; rw [h5] at h4; cases h4
  · rw [← h3, show (W.st u i).pc = 2711 from h]; decide

variable (hx : (k.prog d).Executes W.runs W.H) (hd : (k.prog d).Complete W.runs)
include hx hd

/-- **In a run that ended each letter is waited for in its block**, before the farewell. -/
theorem waited_for {c n : Nat} {u : Thread k} {iu : Nat} (h1 : iu < (W.runs u).length) (h2 : W.Past u iu) (h3 : ld u.1 + ln u = c) (h3' : ln u < 2) (h4 : u.1.val = ld c) (h5 : wp u = 7) (h6 : cnt (W.st u) 1270 iu = n + 1) :
    ∃ (v : Thread k) (jq : Nat) (q : W.E) (x : Val), Con v ∧ v.1.val = c ∧ jq < (W.runs v).length ∧ W.pc v jq = (lp v).K ∧ rnd W v jq = n ∧ Fore W v jq ∧ W.H.ev q = .own v (v, jq) 1 (.acc ⟨mb v.1 (205904 + 8 * (n % 2)), .read (.strong .acquire .cta) (.wait (.parity (n / 2 % 2 == 1))) x⟩) := by
  have hc : c < 148 := by have := W.set.cta u; unfold ld at h3 h4; omega
  obtain ⟨v, v1, v2, -⟩ := W.thread c 4 0 hc (by decide) (by decide)
  have hcon : Con v := ⟨by omega, by omega⟩
  -- its barrier, and the end's letter that it read
  obtain ⟨b, b1, b2, -⟩ := W.thread 0 0 0 (by decide) (by decide) (by decide)
  obtain ⟨z, m, hz, haft⟩ := last_exit told_all_right hx hd b2
  obtain ⟨I, hI, hp, hbar⟩ := all_gone hz haft v (by omega)
  obtain ⟨r, n', u', iu', e, j, y, he, -, hr, hT⟩ := read_end hcon hI hp hbar
  have hu : u' = u := thr_ext (hT.2.2.2.1.trans (by rw [v1, h4])) (hT.2.2.2.2.1.trans h5.symm) (by have a := hT.2.2.1; have b := hT.2.2.2.1; rw [v1] at a b; unfold ld at a b h3 h4; omega)
  subst hu
  have hpc : W.pc u' iu' = 2711 := by
    rcases stand W.told_lanes hT with ⟨h, -⟩ | ⟨-, J', s', g', T', -, -, -, -, h7, tm, h8, h9⟩
    · exact h
    · exfalso
      obtain rfl : tm = .var 138404 := by simpa [taskV] using h8.symm
      simp only [Term.eval, h7.2.2.2.1] at h9
      rcases kd_cases s' with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] at h9 <;> cases h9
  have hle := end_last hT.1 hpc h1
  rw [h6, hT.2.2.2.2.2.1] at hle
  obtain ⟨jq, q, x, q1, q2, q3, q4⟩ := cons_there he (n := n) (by omega)
  have hjl : jq < (W.runs v).length := q1.trans (in_run he)
  exact ⟨v, jq, q, x, hcon, v1, hjl, q2, q3, fore_con hcon hjl (past_of q4) (by rw [q2]; exact (con_K hcon).1), q4⟩

/-- **An arrival at a barrier of the tasks falls into the block's life.** -/
theorem arr_life {w : TW} {m p : Nat} {a : W.E} (h : (taskP W).arr w m p a) (hc2 : w.fill = false → w.c % 2 = 0) : W.H.InLifetime w.c a := by
  obtain ⟨f, c, s⟩ := w
  cases f with
  | true =>
    obtain ⟨hs, u, iu, i0, hp, hi, h0, hln, h1, h2, hh⟩ := arr_fill.1 h
    have hfl : fillA (W.pc u iu) = true ∨ fillS (W.pc u iu) = true := h2.imp (fun h => h.2.1) fun h => h.2.1
    obtain ⟨w7, r0⟩ := sched hi hp (sched_line hfl)
    have hu : u.1.val = ld c := by unfold rk at r0; unfold ld at h0 ⊢; omega
    have hc : c < 148 := by have := W.set.cta u; unfold ld at h0 hu; omega
    have hpc : 120 ≤ W.pc u iu := by
      simp only [fillA, fillS, Bool.or_eq_true, Nat.beq_eq] at hfl; omega
    obtain ⟨j0, y0, hroot⟩ := hh.root
    rcases h2 with ⟨rfl, h3, rfl⟩ | ⟨rfl, h3, h4⟩
    · -- its own arrival
      refine lives hx hd told_all_right hc hroot hpc (by rw [hu]; unfold ld; omega) (.inl rfl) hroot (fore_sched w7 hi hp ?_) (by
        rcases hh.upd with ⟨-, _, _, _, h6, -⟩ | ⟨_, h6⟩
        · simp [Exec.tcgen05, h6]
        · rw [h6] at hroot; cases hroot) (.inl rfl)
      simp only [fillA, Bool.or_eq_true, Nat.beq_eq] at h3
      rcases h3 with h3 | h3 <;> rw [h3] <;> decide
    · obtain ⟨v, jq, q, x, g1, g2, g3, g4, g5, g6, g7⟩ := waited_for hx hd (n := 2 * m + s) hi hp h0 hln hu w7 h1
      have hq : (taskP W).wait ⟨true, c, s⟩ (m + 1) q := wait_fill.2 ⟨hs, v, jq, 2 * m + s, x, g3, g2, by omega, g1, g4, g5, by omega, by
        rw [g7, g2, show (2 * m + s) % 2 = s by omega, show ((2 * m + s) / 2 % 2 == 1) = ((m + 1) % 2 == 0) by rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]; omega]⟩
      obtain ⟨u', iu', i0', a', v', f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, -, f12⟩ := heard_fill hq (Nat.lt_succ_self m) (h := half (W.pc u iu)) (by unfold half; cases Nat.beq (W.pc u iu) 2691 || Nat.beq (W.pc u iu) 2713 <;> decide)
      have h' : (taskP W).arr ⟨true, c, s⟩ m (1 + half (W.pc u iu)) a' := arr_fill.2 ⟨hs, u', iu', i0', f1, f2, f3, f4, f7, .inr ⟨by rw [f9], f8, f10⟩, ⟨0, _, f10⟩, .inr ⟨v', by rw [ite_eq_right (by omega)]; exact f11⟩⟩
      obtain rfl := W.rules.unique h h'
      refine lives hx hd told_all_right hc f10 ?_ (by rw [f5]; unfold ld; omega) (.inr (by simp [Exec.issueOf, f11])) g7 g6 (by simp [Exec.tcgen05, g7]) (.inr ?_)
      · simp only [fillS, Bool.or_eq_true, Nat.beq_eq] at f8; omega
      · refine Exec.BasePath.reach (.single (f12.edge (fun h => ?_) (not_restrictedFence_acc g7)))
        obtain ⟨_, _, _, _, h⟩ := h
        rw [f11] at h; cases h
  | false =>
    obtain ⟨hs, t, i, i0, hp, hi, hcon, h1, h2, h3, h4, rfl, hh⟩ := arr_free.1 h
    obtain ⟨j0, y0, hroot⟩ := hh.root
    have hA := (con_K hcon).2
    refine lives hx hd told_all_right (show c < 148 by have := W.set.cta t; unfold ld at h1; omega) hroot (by rw [h2]; exact (con_text.1 _ hA).1) (show ld c = ld t.1 by rw [← h1]; unfold ld; omega) (.inl rfl) hroot (fore_con hcon hi hp (by rw [h2]; exact hA)) (by
      rcases hh.upd with ⟨-, _, _, _, h6, -⟩ | ⟨_, h6⟩
      · simp [Exec.tcgen05, h6]
      · rw [h6] at hroot; cases hroot) (.inl rfl)
omit hd
/-- **The barriers of the tasks are safe.** -/
theorem safe_ring {c o : Nat} (h1 : 205904 ≤ o) (h2 : o < 205936) : Safe W (sm c o) := by
  have TN := told_all_right W
  obtain ⟨w, hs, hwc, ho⟩ : ∃ w : TW, w.s < 2 ∧ w.c = c ∧ w.off ≤ o ∧ o < w.off + 8 := by
    by_cases h : o < 205920
    · exact ⟨⟨true, c, (o - 205904) / 8⟩, by simp only; omega, rfl, by simp only [TW.off, ite_true]; omega⟩
    · exact ⟨⟨false, c, (o - 205920) / 8⟩, by simp only; omega, rfl, by simp only [TW.off, Bool.false_eq_true, ite_false]; omega⟩
  subst hwc
  obtain ⟨hs1, hs2, -⟩ := home_sm W w.c o
  have use := fun {e : W.E} (hi : ¬W.H.IsInit e) (hm : W.H.IsMemOp e) (hl : W.H.In e (sm w.c o)) => ring_use TN taskUse_ok hx hs hl ho hi hm
  have init : ∀ {v}, W.H.IsInit v → W.H.In v (sm w.c o) → (W.H.wv v).obj = false := fun {v} hv hvl => by
    obtain ⟨l, x, hv⟩ := hv
    simp only [Exec.In, Exec.fp, hv, List.mem_singleton] at hvl
    subst hvl
    rw [sm_def] at hv
    simp only [Exec.wv, hv, W.he.initial_value hv]; rfl
  -- one event sets it up
  have one : ∀ {e e'}, W.Starts w e → W.Starts w e' → e = e' := fun {e e'} h h' => by
    obtain ⟨p, n0, n1, u, iz, n, g1, g2, g3, g4, g5, g6⟩ := h
    obtain ⟨p', n0', n1', u', iz', n', g1', g2', g3', g4', g5', g6'⟩ := h'
    have key : ∀ x ∈ inits, ∀ x' ∈ inits, x.2.1 = x'.2.1 → x.1 = x'.1 := by decide +kernel
    obtain rfl : p = p' := key _ g1 _ g1' rfl
    obtain ⟨rfl, rfl⟩ := init_once g1 (Fin.ext (g2.trans g2'.symm)) g4 g5 g3 g4' g5' g3'
    obtain ⟨-, n2, -, h6⟩ := init_at g1 g4 g5 g3
    exact own_one (List.getElem?_eq_getElem g4) (by rw [h6]; rfl) g6 g6'
  have mine : ∀ {e}, W.Starts w e → ¬W.H.Remote e (sm w.c o) := fun {e} h hr => by
    obtain ⟨_, _, _, u, _, _, _, g2, _, _, _, g6⟩ := h
    refine hr.2.2.2 ?_
    rw [hs1]; unfold Exec.originCta; rw [g6]; exact (cta_own g6).trans g2
  by_cases act : (taskP W).Active w ∧ (w.fill = false → w.c % 2 = 0)
  · obtain ⟨act, hc⟩ := act
    obtain ⟨z, hz⟩ := W.rules.word w act
    -- the word's start is that event
    obtain ⟨l0, hl0⟩ := hz.byte
    have hzs : W.Starts w z ∧ W.H.In z (sm w.c o) := by
      have in_z : ∀ l, W.H.In z l ↔ l ∈ mb w.c w.off := by
        obtain ⟨e, h | ⟨m, h⟩⟩ := act
        · obtain ⟨m, p, h'⟩ := id h
          intro l; rw [← (hz.arr e h l), Exec.In, (ring_arr h').2.2.2]
        · have hf : W.H.fp e = mb w.c w.off := by
            obtain ⟨f, c, s⟩ := w
            cases f with
            | true => obtain ⟨-, t, i, n, v, -, -, -, -, -, -, -, hq⟩ := wait_fill.1 h; simp only [Exec.fp, hq]; rfl
            | false => obtain ⟨-, t, i, n, v, -, -, -, -, -, -, hq⟩ := wait_free.1 h; simp only [Exec.fp, hq]; rfl
          intro l; rw [← (hz.wait e ⟨m, h⟩ l), Exec.In, hf]
      have hl := (in_z _).2 (mem_mb.2 ⟨rfl, ho.1, ho.2⟩)
      have hi : ¬W.H.IsInit z := by
        rintro ⟨l, x, h⟩
        have h1 := (in_z _).2 (mem_mb.2 ⟨rfl, le_rfl, Nat.lt_add_of_pos_right (by decide)⟩)
        have h2 := (in_z _).2 (mem_mb.2 ⟨rfl, Nat.le_succ w.off, by omega⟩)
        simp only [Exec.In, Exec.fp, h, List.mem_singleton] at h1 h2
        have := (sm_inj (h1.trans h2.symm)).2; omega
      rcases use hi (.inr hz.writes) hl with h | ⟨⟨m, p, h⟩, -⟩ | ⟨h, -⟩
      · exact ⟨h, hl⟩
      · exact (hz.fresh (((ring_arr h).2.1.modifies (Mode.upd_obj ..)).reads)).elim
      · exact (h hz.writes).elim
    obtain ⟨p, n0, n1, u, iz, n, g1, g2, g3, g4, g5, g6⟩ := id hzs.1
    have in_z : ∀ {l}, W.H.In z l ↔ l ∈ mb w.c w.off := fun {l} => by unfold Exec.In Exec.fp; rw [g6]; exact Iff.rfl
    refine hz.guarded W.rules W.ha ⟨_, _, _, _, _, g6⟩ hzs.2 (by cases hf : w.fill <;> simp [taskP, hf, Mode.named]) (fun {e} hi hm hl => ?_) init (by rw [hs2]; decide) fun hd e hr => ?_
    · rcases use hi hm hl with h | ⟨⟨m, p, h⟩, -⟩ | ⟨-, t, i, j, sem, us, v, b, h, hu, -⟩
      · exact .inl (one h hzs.1)
      · obtain ⟨-, a1, a2, a3⟩ := ring_arr h
        have hr := a1.modifies (Mode.upd_obj ..)
        exact .inr ⟨hr.reads, a2, fun l => by rw [in_z, Exec.In, a3], .inl hr.writes⟩
      · have fp : W.H.SameFp e z := fun l => by rw [in_z]; unfold Exec.In Exec.fp; rw [h]; exact Iff.rfl
        rcases hu with rfl | ⟨rfl, o1, sc, rfl⟩
        · exact .inr ⟨by simp [Exec.Reads, Exec.acc?, h, Op.reads, Op.mapR], by simp [Exec.obj, Exec.acc?, h, Op.obj, Cond.obj, Op.mapR], fp, .inr (.inr ⟨_, _, _, _, _, _, _, h⟩)⟩
        · exact .inr ⟨by simp [Exec.Reads, Exec.acc?, h, Op.reads, Op.mapR], by simp [Exec.obj, Exec.acc?, h, Op.obj, Cond.obj, Op.mapR], fp, .inr (.inl ⟨_, _, _, _, _, _, _, _, h⟩)⟩
    · rw [hs1]
      rcases use hr.not_init hr.1 hr.2.1 with h | ⟨⟨m, p, h⟩, hc⟩ | ⟨-, t, i, j, sem, us, v, b, h, -, ht, -⟩
      · exact (mine h hr).elim
      · exact arr_life hx hd h hc
      · exact (hr.2.2.2 (by rw [hs1]; unfold Exec.originCta; rw [h]; exact (cta_own h).trans ht)).elim
  · -- nobody but what sets it up
    have only : ∀ {e}, ¬W.H.IsInit e → W.H.IsMemOp e → W.H.In e (sm w.c o) → W.Starts w e := fun {e} hi hm hl => by
      rcases use hi hm hl with h | ⟨⟨m, p, h⟩, hc⟩ | ⟨-, t, i, j, sem, us, v, b, h, -, -, h3, h4⟩
      · exact h
      · exact (act ⟨⟨e, .inl ⟨m, p, h⟩⟩, hc⟩).elim
      · exact (act ⟨h3, h4⟩).elim
    by_cases h : ∃ e, ¬W.H.IsInit e ∧ W.H.IsMemOp e ∧ W.H.In e (sm w.c o)
    · obtain ⟨z, z1, z2, z3⟩ := h
      have hz := only z1 z2 z3
      obtain ⟨p, n0, n1, u, iz, n, _, _, _, _, _, g6⟩ := id hz
      exact Protected.lone W.ha z g6 (fun h1 h2 h3 => one (only h1 h2 h3) hz) init (by rw [hs2]; decide) fun hr => mine (only hr.not_init hr.1 hr.2.1) hr
    · have no : ∀ {e}, ¬W.H.IsInit e → W.H.IsMemOp e → W.H.In e (sm w.c o) → False := fun h1 h2 h3 => h ⟨_, h1, h2, h3⟩
      exact ⟨fun _ hw _ hi _ hl _ _ => (no hi (.inr hw) hl).elim, fun hr hi _ hl _ _ => (no hi (.inl hr) hl).elim, fun _ _ hi hm hl => (no hi hm hl).elim, fun _ _ _ hb hi _ hl => no hi (.inr hb.1) hl, fun _ _ hi hm hl => (no hi hm hl).elim, fun _ _ hr => (no hr.not_init hr.1 hr.2.1).elim, fun _ _ _ hw hi hl _ => (no hi (.inr hw) hl).elim⟩

/-- And their updates wait for the phase before. -/
theorem safe_tasks : SafeMb W 205904 205936 := by
  refine ⟨fun c o h1 h2 => safe_ring hx h1 h2, fun c o a h1 h2 hmb hl => ?_⟩
  obtain ⟨w, hs, hwc, ho⟩ : ∃ w : TW, w.s < 2 ∧ w.c = c ∧ w.off ≤ o ∧ o < w.off + 8 := by
    by_cases h : o < 205920
    · exact ⟨⟨true, c, (o - 205904) / 8⟩, by simp only; omega, rfl, by simp only [TW.off, ite_true]; omega⟩
    · exact ⟨⟨false, c, (o - 205920) / 8⟩, by simp only; omega, rfl, by simp only [TW.off, Bool.false_eq_true, ite_false]; omega⟩
  subst hwc
  have hu : (W.H.upd? a).isSome := by rcases hmb with ⟨_, _, h⟩ | h <;> rw [h] <;> rfl
  have hw : W.H.Writes a ∧ ¬W.H.IsInit a := by
    unfold Exec.upd? at hu
    cases h : W.H.ev a with
    | init => simp [Exec.acc?, h] at hu
    | own t r j x => cases x with
      | acc b => rcases b with ⟨f, op⟩; cases op <;> simp [Exec.acc?, h, Op.mapR] at hu; exact ⟨by simp [Exec.Writes, Exec.acc?, h, Op.writes, Op.mapR], not_init_own h⟩
      | _ => simp [Exec.acc?, h] at hu
    | unit i0 b => rcases b with ⟨f, op⟩; cases op <;> simp [Exec.acc?, h] at hu; exact ⟨by simp [Exec.Writes, Exec.acc?, h, Op.writes], by rintro ⟨_, _, h'⟩; rw [h] at h'; cases h'⟩
  rcases ring_use (told_all_right W) taskUse_ok hx hs hl ho hw.2 (.inr hw.1) with ⟨_, _, _, u, iz, n, -, -, -, -, -, h⟩ | ⟨⟨m, p, h⟩, -⟩ | ⟨h, -⟩
  · exfalso; simp [Exec.upd?, Exec.acc?, h] at hu
  · exact waited W.rules ⟨m, p, h⟩ hmb
  · exact (h hw.1).elim
end World
end Lachesis.MegaMoe
#print axioms Lachesis.MegaMoe.World.safe_tasks
