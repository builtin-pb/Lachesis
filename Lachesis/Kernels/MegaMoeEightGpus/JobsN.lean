import Kernels.MegaMoeEightGpus.JobsN1
import Kernels.MegaMoeEightGpus.JobsT
import Kernels.MegaMoeEightGpus.CellsA
import Kernels.MegaMoeEightGpus.OthersT
import Kernels.MegaMoeEightGpus.Jobs16
import Kernels.MegaMoeEightGpus.Rooms

/-! # The tasks' words and their barriers are safe -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World Exec.Ring

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C}

def conLs : List Nat := taskLd ++ [1293, 1646, 2114, 2504, 3464] ++ [1221, 1636, 2099, 2490, 3436]
/-- The lines of each consumer's rounds before its barrier. -/
def conDays : List (Nat × List (Nat × Nat × Int)) := [(768, [(0, 286, 0), (1088, 1092, 0), (1211, 1227, 0), (1288, 1450, 0)]), (3072, [(0, 286, 0), (1088, 1094, 0), (1095, 1102, 0), (1450, 1952, 0)]), (12288, [(0, 286, 0), (1088, 1090, 0), (1102, 1104, 0), (1952, 1954, 0), (1959, 2377, 0)]), (12288, [(0, 286, 0), (1088, 1090, 0), (1102, 1104, 0), (1952, 1959, 0), (2394, 2626, 0)])]
theorem con_text : (∀ p ∈ conLs, 120 ≤ p ∧ p < 6503 ∧ p ∉ barLs 9 ∧ p ≠ 5777 ∧ ∀ j < 32, (roleAt p).testBit j = true → j / 2 < 8 → ∃ x ∈ conDays, tab x.2 p = some 0) ∧ ∀ p ∈ conLs, ∀ j < 32, (roleAt p).testBit j = true → 8 ≤ j / 2 → tab [(0, 286, 0), (1088, 1095, 0), (1102, 1107, 0), (3249, 5767, 0), (6492, 6502, 0)] p = some 0 := by decide +kernel
theorem day_ok : ∀ x ∈ conDays, ∀ q < tlen, potOk (tab x.2) [(1286, 1), (2392, 1), (3247, 1), (5774, 1), (6485, 1)] q = true := by
  obtain ⟨f1, f2, f3, f4, -⟩ := fore_loads
  intro x hx
  simp only [conDays, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  exacts [f1, f2, f3, f4]

/-- An arrival of a plan waits for the phase before. -/
theorem plan_waited {W : World k C} {B : Type} {P : Exec.Ring.Plan B W.E} (H : P.Rules W.H) {w : B} {a : W.E} (h : P.Arr w a) (hmb : W.H.mbUpdate a) : Waited W a := by
  intro hpos
  obtain ⟨m, p, ha⟩ := h
  have hp := ((H.good W.ha a).arr ha).phase
  cases m with
  | zero => omega
  | succ m =>
    obtain ⟨q, hq, hbef, heq⟩ := H.return_path W.ha ha
    have ha' : P.Arr w a := ⟨_, _, ha⟩
    have hq' : P.Wait w q := ⟨_, hq⟩
    obtain ⟨z, hw⟩ := H.word w ⟨a, .inl ha'⟩
    have hr := H.waiting W.ha hw hq'
    have hfp : W.H.SameFp q a := fun l => (hr.fp l).trans (hw.arr a ha' l).symm
    rcases H.test hq with ⟨_, hc⟩ | ⟨hnamed, _⟩
    · exact ⟨q, (hc.returns W.ha).query _ rfl, hfp, heq.trans hp.symm, .inr hbef, hw.no_reset H W.ha ha' hr⟩
    have hu := ((H.update ha).modifies (Exec.Ring.Mode.upd_obj ..)).update
    cases he : P.mode w <;> simp [he, Exec.Ring.Mode.named] at hnamed
    simp [mbUpdate, hu, he, Exec.Ring.Mode.upd] at hmb
theorem late_mask (W : World k C) {t : Thread k} (hw : 8 ≤ wp t) : (4294901760 : Nat).testBit (2 * wp t + rk t) = true := by
  have := rk_lt t; have := W.wp_lt t
  exact (by decide : ∀ j < 32, 16 ≤ j → (4294901760 : Nat).testBit j = true) _ (by omega) (by omega)

namespace World
/-- What a lane does in the rounds of its tasks is before the farewell. -/
theorem fore_con {v : Thread k} (hc : Con v) {r : Nat} (hr : r < (W.runs v).length) (hp : W.Past v r) (h : W.pc v r ∈ conLs) : Fore W v r := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := con_text.1 _ h
  have hro := role hr hp ⟨by omega, h2⟩
  have hw := W.wp_lt v; have hk := rk_lt v
  have hcv := hc.1
  unfold Fore
  rw [ite_eq_right (by omega)]
  by_cases h8 : wp v < 8
  · rw [ite_eq_left h8]
    obtain ⟨x, hx, h6⟩ := h5 _ (by omega) hro (by omega)
    exact ⟨fore_of (day_ok x hx) hr.le (by unfold tlen; omega) h6, h3⟩
  · rw [ite_eq_right h8]
    have h6 := con_text.2 _ h _ (by omega) hro (by omega)
    have h7 := (W.way v).pot fore_loads.2.2.2.2 hr.le (a := 0) (by change W.pc v r < _; unfold tlen; omega) h6
    simp only [weigh, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h7
    exact ⟨by omega, h4⟩

theorem con_K {v : Thread k} (hc : Con v) : (lp v).K ∈ conLs ∧ (lp v).A ∈ conLs := lp_ok v (fun L => L.K ∈ conLs ∧ L.A ∈ conLs) (by decide)

/-- **Whatever a unit or a thread does at a block's shared memory falls into its life**, if somebody of its block hears of it before the farewell. -/
theorem lives (U : W.X.Each Uses) (O : Opened W) (hx : k.prog.Executes W.X.all W.H) (ok : ¬W.H.Failed) (hd : k.prog.Complete W.X.all) {c : Nat} (hc : c < 148) {e e0 r : W.E} {t v : Thread k} {i j jr jr' : Nat} {y yr : Ev Loc} (h0 : W.H.ev e0 = .own t (t, i) j y) (hpc : 120 ≤ W.pc t i ∧ W.pc t i < 6503) (hl : ld c = ld t.1)
    (hroot : e0 = e ∨ W.H.issueOf e = some e0) (hr : W.H.ev r = .own v (v, jr) jr' yr) (hf : Fore W v jr) (c1 : W.H.tcgen05 r = false) (her : e = r ∨ W.H.BaseCause e r) : W.H.InLifetime (k.κ.val, c) e := by
  obtain ⟨s, s1, s2, s3⟩ := born h0 hpc hc hl
  obtain ⟨u, u1, u2, -⟩ := W.thread c 8 0 hc (by decide) (by decide)
  obtain ⟨z, m, q, hz, hz'⟩ := World.exits hx ok hd u
  have ha : Aft W u m := by
    refine .inr ⟨by omega, ?_⟩
    have h1 := a5419
    rw [Bool.and_eq_true] at h1
    exact cnt_at h1.1 (late_mask W (by omega)) shuns_nil (ev_lt hz) (past_of hz) (by rw [hz']; decide) (by omega)
  have h2 := grid_cross U O.begins hr hz hf ha c1 (by simp [Exec.tcgen05, hz])
  refine ⟨⟨s, s1, s2, .inr ?_⟩, z, ⟨_, _, _, hz⟩, by rw [cta_own hz, u1], .inl ?_⟩
  · rcases hroot with rfl | h
    · exact s3
    · exact s3.tail (.inl (.inr (.inl h)))
  · rcases her with rfl | h
    · exact h2.reach
    · exact h.path h2

variable (U : W.X.Each Uses) (S : Sums W) (O : Opened W) (TN : ToldAll W) (ok : ¬W.H.Failed) (hx : k.prog.Executes W.X.all W.H) (hd : k.prog.Complete W.X.all)
include U S O ok hx hd

/-- **In a run that ended each letter is waited for in its block**, before the farewell. -/
theorem waited_for {c n : Nat} {u : Thread k} {iu : Nat} (h1 : iu < (W.runs u).length) (h2 : W.Past u iu) (h3 : ld u.1 + ln u = c) (h3' : ln u < 2) (h4 : u.1.val = ld c) (h5 : wp u = 7) (h6 : W.tn u iu = n) :
    ∃ (v : Thread k) (jq : Nat) (q : W.E) (x : Val), Con v ∧ v.1.val = c ∧ jq < (W.runs v).length ∧ W.pc v jq = (lp v).K ∧ rnd W v jq = n ∧ Fore W v jq ∧ W.H.ev q = .own v (v, jq) 1 (.acc ⟨mb k v.1 (229728 + 8 * (n % 2)), .read (.strong .acquire .cta) (.wait (.parity (n / 2 % 2 == 1))) x⟩) := by
  have hc : c < 148 := by have := W.set.cta u; unfold ld at h3 h4; omega
  obtain ⟨v, v1, v2, -⟩ := W.thread c 4 0 hc (by decide) (by decide)
  have hcon : Con v := ⟨by omega, by omega⟩
  -- its barrier, and the end's letter that it read
  obtain ⟨b, b1, b2, -⟩ := W.thread c 8 0 hc (by decide) (by decide)
  obtain ⟨z, m, q0, hz, hz'⟩ := World.exits hx ok hd b
  have haft : Aft W b m := by
    refine .inr ⟨by omega, ?_⟩
    have h1 := a5419
    rw [Bool.and_eq_true] at h1
    exact cnt_at h1.1 (late_mask W (by omega)) shuns_nil (ev_lt hz) (past_of hz) (by rw [hz']; decide) (by omega)
  obtain ⟨I, hI, hp, hbar⟩ := all_gone U O.begins hz haft v (by omega)
  obtain ⟨r, n', u', iu', e, j, y, he, -, hr, hT⟩ := read_end hcon hI hp hbar
  have hu : u' = u := thr_ext (hT.2.2.2.1.trans (by rw [v1, h4])) (hT.2.2.2.2.1.trans h5.symm) (by have a := hT.2.2.1; have b := hT.2.2.2.1; rw [v1] at a b; unfold ld at a b h3 h4; omega)
  subst hu
  have hle : n ≤ n' := h6 ▸ end_turns S hT h1.le
  obtain ⟨jq, q, x, q1, q2, q3, q4⟩ := cons_there he (n := n) (by omega)
  have hjl : jq < (W.runs v).length := q1.trans (in_run he)
  exact ⟨v, jq, q, x, hcon, v1, hjl, q2, q3, fore_con hcon hjl (past_of q4) (by rw [q2]; exact (con_K hcon).1), q4⟩

/-- **An arrival at a barrier of the tasks falls into the block's life.** -/
theorem arr_life {w : TW} {m p : Nat} {a : W.E} (h : (taskP W).arr w m p a) (hc2 : w.fill = false → w.c % 2 = 0) : W.H.InLifetime (k.κ.val, w.c) a := by
  obtain ⟨f, c, s⟩ := w
  cases f with
  | true =>
    obtain ⟨hs, u, iu, i0, hp, hi, h0, hln, h1, h2, hh⟩ := arr_fill.1 h
    have hfl : fillA (W.pc u iu) = true ∨ fillS (W.pc u iu) = true := h2.imp (fun h => h.2.1) fun h => h.2.1
    obtain ⟨w7, r0⟩ := at_sched hi hp (fills_sched hfl)
    have hu : u.1.val = ld c := by unfold rk at r0; unfold ld at h0 ⊢; omega
    have hc : c < 148 := by have := W.set.cta u; unfold ld at h0 hu; omega
    have hpc := (by decide : ∀ p ∈ fillsA ++ fillsS, 1109 ≤ p ∧ p < 1211 ∨ 2626 ≤ p ∧ p < 3245) _ (List.mem_append.2 (hfl.imp fillA_mem.1 fillS_mem.1))
    obtain ⟨j0, y0, hroot⟩ := hh.root
    rcases h2 with ⟨rfl, h3, rfl⟩ | ⟨rfl, h3, h4⟩
    · -- its own arrival
      refine lives U O hx ok hd hc hroot (by omega) (by rw [hu]; unfold ld; omega) (.inl rfl) hroot (draw_early hi hp hpc) (by
        rcases hh.upd with ⟨-, _, _, _, h6, -⟩ | ⟨_, h6⟩
        · simp [Exec.tcgen05, h6]
        · rw [h6] at hroot; cases hroot) (.inl rfl)
    · obtain ⟨v, jq, q, x, g1, g2, g3, g4, g5, g6, g7⟩ := waited_for U S O ok hx hd (n := 2 * m + s) hi hp h0 hln hu w7 h1
      have hq : (taskP W).wait ⟨true, c, s⟩ (m + 1) q := wait_fill.2 ⟨hs, v, jq, 2 * m + s, x, g3, g2, by omega, g1, g4, g5, by omega, by
        rw [g7, g2, show (2 * m + s) % 2 = s by omega, show ((2 * m + s) / 2 % 2 == 1) = ((m + 1) % 2 == 0) by rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]; omega]⟩
      obtain ⟨u', iu', i0', a', v', f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, -, f12⟩ := heard_fill hq (Nat.lt_succ_self m) (h := MegaMoeEightGpus.half (W.pc u iu)) (by unfold MegaMoeEightGpus.half; cases [1203, 2707, 3109, 3207, 3231].any (Nat.beq (W.pc u iu)) <;> decide)
      have h' : (taskP W).arr ⟨true, c, s⟩ m (1 + MegaMoeEightGpus.half (W.pc u iu)) a' := arr_fill.2 ⟨hs, u', iu', i0', f1, f2, f3, f4, f7, .inr ⟨by rw [f9], f8, f10⟩, ⟨0, _, f10⟩, .inr ⟨v', by rw [ite_eq_right (by omega)]; exact f11⟩⟩
      obtain rfl := W.rules.unique h h'
      refine lives U O hx ok hd hc f10 ?_ (by rw [f5]; unfold ld; omega) (.inr (by simp [Exec.issueOf, f11])) g7 g6 (by simp [Exec.tcgen05, g7]) (.inr ?_)
      · exact (by decide : ∀ p ∈ fillsS, 120 ≤ p ∧ p < 6503) _ (fillS_mem.1 f8)
      · refine Exec.BasePath.reach (.single (f12.edge (fun h => ?_) (not_restrictedFence_acc g7)))
        obtain ⟨_, _, _, _, h⟩ := h
        rw [f11] at h; cases h
  | false =>
    obtain ⟨hs, t, i, i0, hp, hi, hcon, h1, h2, h3, h4, rfl, hh⟩ := arr_free.1 h
    obtain ⟨j0, y0, hroot⟩ := hh.root
    have hA := (con_K hcon).2
    refine lives U O hx ok hd (show c < 148 by have := W.set.cta t; unfold ld at h1; omega) hroot (by rw [h2]; exact ⟨(con_text.1 _ hA).1, (con_text.1 _ hA).2.1⟩) (show ld c = ld t.1 by rw [← h1]; unfold ld; omega) (.inl rfl) hroot (fore_con hcon hi hp (by rw [h2]; exact hA)) (by
      rcases hh.upd with ⟨-, _, _, _, h6, -⟩ | ⟨_, h6⟩
      · simp [Exec.tcgen05, h6]
      · rw [h6] at hroot; cases hroot) (.inl rfl)
omit hd
include TN
/-- **The barriers of the tasks are safe.** -/
theorem safe_ring {c o : Nat} (h1 : 229728 ≤ o) (h2 : o < 229760) : Safe W (sm k c o) := by
  obtain ⟨w, hs, hwc, ho⟩ : ∃ w : TW, w.s < 2 ∧ w.c = c ∧ w.off ≤ o ∧ o < w.off + 8 := by
    by_cases h : o < 229744
    · exact ⟨⟨true, c, (o - 229728) / 8⟩, by simp only; omega, rfl, by simp only [TW.off, ite_true]; omega⟩
    · exact ⟨⟨false, c, (o - 229744) / 8⟩, by simp only; omega, rfl, by simp only [TW.off, Bool.false_eq_true, ite_false]; omega⟩
  subst hwc
  obtain ⟨hs1, hs2⟩ := home_sm W w.c o
  have use := fun {e : W.E} (hi : ¬W.H.IsInit e) (hm : W.H.IsMemOp e) (hl : W.H.In e (sm k w.c o)) => ring_use TN taskUse_ok hx hs hl ho hi hm
  have init : ∀ {v}, W.H.IsInit v → W.H.In v (sm k w.c o) → (W.H.wv v).obj = false := init_sm
  -- one event sets it up
  have one : ∀ {e e'}, W.Starts w e → W.Starts w e' → e = e' := fun {e e'} h h' => by
    obtain ⟨p, n0, n1, u, iz, n, g1, g2, g3, g4, g5, g6⟩ := h
    obtain ⟨p', n0', n1', u', iz', n', g1', g2', g3', g4', g5', g6'⟩ := h'
    have key : ∀ x ∈ inits, ∀ x' ∈ inits, x.2.1 = x'.2.1 → x.1 = x'.1 := by decide +kernel
    obtain rfl : p = p' := key _ g1 _ g1' rfl
    obtain ⟨rfl, rfl⟩ := init_once g1 (Fin.ext (g2.trans g2'.symm)) g4 g5 g3 g4' g5' g3'
    obtain ⟨-, n2, -, h6⟩ := init_at g1 g4 g5 g3
    exact own_one (List.getElem?_eq_getElem g4) (by rw [h6]; rfl) g6 g6'
  have mine : ∀ {e}, W.Starts w e → ¬W.H.Remote e (sm k w.c o) := fun {e} h hr => by
    obtain ⟨_, _, _, u, _, _, _, g2, _, _, _, g6⟩ := h
    refine hr.2.2.2 ?_
    rw [hs1]; unfold Exec.originCta; rw [g6]; exact (cta_own g6).trans (by rw [g2])
  by_cases act : (taskP W).Active w ∧ (w.fill = false → w.c % 2 = 0)
  · obtain ⟨act, hc⟩ := act
    obtain ⟨z, hz⟩ := W.rules.word w act
    -- the word's start is that event
    obtain ⟨l0, hl0⟩ := hz.byte
    have hzs : W.Starts w z ∧ W.H.In z (sm k w.c o) := by
      have in_z : ∀ l, W.H.In z l ↔ l ∈ mb k w.c w.off := by
        obtain ⟨e, h | ⟨m, h⟩⟩ := act
        · obtain ⟨m, p, h'⟩ := id h
          intro l; rw [← (hz.arr e h l), Exec.In, (ring_arr h').2.2.2]
        · have hf : W.H.fp e = mb k w.c w.off := by
            obtain ⟨f, c, s⟩ := w
            cases f with
            | true => obtain ⟨-, t, i, n, v, -, -, -, -, -, -, -, hq⟩ := wait_fill.1 h; exact fp_own_lone hq mb_lone
            | false => obtain ⟨-, t, i, n, v, -, -, -, -, -, hq⟩ := wait_free.1 h; exact fp_own_lone hq mb_lone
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
    have in_z : ∀ {l}, W.H.In z l ↔ l ∈ mb k w.c w.off := fun {l} => by unfold Exec.In; rw [fp_own_lone g6 mb_lone]; exact Iff.rfl
    refine hz.guarded W.rules W.ha ⟨_, _, _, _, _, g6⟩ hzs.2 (by cases hf : w.fill <;> simp [taskP, hf, Mode.named]) (fun {e} hi hm hl => ?_) init (by rw [hs2]; decide) fun hd e hr => ?_
    · rcases use hi hm hl with h | ⟨⟨m, p, h⟩, -⟩ | ⟨-, t, i, j, sem, us, v, b, h, hu, -⟩
      · exact .inl (one h hzs.1)
      · obtain ⟨-, a1, a2, a3⟩ := ring_arr h
        have hr := a1.modifies (Mode.upd_obj ..)
        exact .inr ⟨hr.reads, a2, fun l => by rw [in_z, Exec.In, a3], .inl hr.writes⟩
      · have fp : W.H.SameFp e z := fun l => by rw [in_z]; unfold Exec.In; rw [fp_own_lone h mb_lone]; exact Iff.rfl
        rcases hu with rfl | ⟨rfl, o1, sc, rfl⟩
        · exact .inr ⟨by simp [Exec.Reads, Exec.acc?, h, Op.reads, Op.mapR], by simp [Exec.obj, Exec.acc?, h, Op.obj, Cond.obj, Op.mapR], fp, .inr (.inr ⟨_, _, _, _, _, _, _, h⟩)⟩
        · exact .inr ⟨by simp [Exec.Reads, Exec.acc?, h, Op.reads, Op.mapR], by simp [Exec.obj, Exec.acc?, h, Op.obj, Cond.obj, Op.mapR], fp, .inr (.inl ⟨_, _, _, _, _, _, _, _, h⟩)⟩
    · rw [hs1]
      rcases use hr.not_init hr.1 hr.2.1 with h | ⟨⟨m, p, h⟩, hc⟩ | ⟨-, t, i, j, sem, us, v, b, h, -, ht, -⟩
      · exact (mine h hr).elim
      · exact arr_life U S O ok hx hd h hc
      · exact (hr.2.2.2 (by rw [hs1]; unfold Exec.originCta; rw [h]; exact (cta_own h).trans (by rw [ht]))).elim
  · -- nobody but what sets it up
    have only : ∀ {e}, ¬W.H.IsInit e → W.H.IsMemOp e → W.H.In e (sm k w.c o) → W.Starts w e := fun {e} hi hm hl => by
      rcases use hi hm hl with h | ⟨⟨m, p, h⟩, hc⟩ | ⟨-, t, i, j, sem, us, v, b, h, -, -, h3, h4⟩
      · exact h
      · exact (act ⟨⟨e, .inl ⟨m, p, h⟩⟩, hc⟩).elim
      · exact (act ⟨h3, h4⟩).elim
    by_cases h : ∃ e, ¬W.H.IsInit e ∧ W.H.IsMemOp e ∧ W.H.In e (sm k w.c o)
    · obtain ⟨z, z1, z2, z3⟩ := h
      have hz := only z1 z2 z3
      obtain ⟨p, n0, n1, u, iz, n, _, _, _, _, _, g6⟩ := id hz
      exact Protected.lone W.ha z g6 (fun h1 h2 h3 => one (only h1 h2 h3) hz) init (by rw [hs2]; decide) fun hr => mine (only hr.not_init hr.1 hr.2.1) hr
    · have no : ∀ {e}, ¬W.H.IsInit e → W.H.IsMemOp e → W.H.In e (sm k w.c o) → False := fun h1 h2 h3 => h ⟨_, h1, h2, h3⟩
      exact ⟨fun _ hw _ hi _ hl _ _ => (no hi (.inr hw) hl).elim, fun hr hi _ hl _ _ => (no hi (.inl hr) hl).elim, fun _ _ hi hm hl => (no hi hm hl).elim, fun _ _ _ hb hi _ hl => no hi (.inr hb.1) hl, fun _ _ hi hm hl => (no hi hm hl).elim, fun _ _ hr => (no hr.not_init hr.1 hr.2.1).elim, fun _ _ _ hw hi hl _ => (no hi (.inr hw) hl).elim⟩

/-- And their updates wait for the phase before. -/
theorem safe_tasks : SafeMb W 229728 229760 := by
  refine ⟨fun c o h1 h2 => safe_ring U S O TN ok hx h1 h2, fun c o a h1 h2 hmb hl => ?_⟩
  obtain ⟨w, hs, hwc, ho⟩ : ∃ w : TW, w.s < 2 ∧ w.c = c ∧ w.off ≤ o ∧ o < w.off + 8 := by
    by_cases h : o < 229744
    · exact ⟨⟨true, c, (o - 229728) / 8⟩, by simp only; omega, rfl, by simp only [TW.off, ite_true]; omega⟩
    · exact ⟨⟨false, c, (o - 229744) / 8⟩, by simp only; omega, rfl, by simp only [TW.off, Bool.false_eq_true, ite_false]; omega⟩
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
  rcases ring_use TN taskUse_ok hx hs hl ho hw.2 (.inr hw.1) with ⟨_, _, _, u, iz, n, -, -, -, -, -, h⟩ | ⟨⟨m, p, h⟩, -⟩ | ⟨h, -⟩
  · exfalso; simp [Exec.upd?, Exec.acc?, h] at hu
  · exact plan_waited W.rules ⟨m, p, h⟩ hmb
  · exact (h hw.1).elim
end World
end Lachesis.MegaMoeEightGpus
