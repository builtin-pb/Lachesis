import Kernels.MegaMoeEightGpus.StageY
import Kernels.MegaMoeEightGpus.Turn

/-! # What a returned wait has heard, by lines, steps and rounds -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World Exec.Ring2

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C}
namespace World

theorem rmw_sem {fp fp' : List Loc} {sm sm' : Strength (Rd × Wr)} {u u' : Upd} {w w' : Option (Use .thread)} {v v' : Val} (h : (⟨fp, .rmw sm u w v⟩ : Access Loc Empty .thread) = ⟨fp', .rmw sm' u' w' v'⟩) : sm = sm' := by cases h; rfl

/-- An update that a wait has seen, by the wait's plan: with its strength, what the wait observes. `lead` is an arrival made to the pair's first block, which is relaxed. -/
theorem heard_mk {t t' : Thread k} {i i' c o x : Nat} {z : Int} {a i0 q : W.E} {o' : Rd} {sq : Scope} {cd : Cond} {v : Val} (h : Hit W t i c o (.mb x z) a i0) (hq : W.H.ev q = .own t' (t', i') 1 (.acc ⟨mb k c o, .read (.strong o' sq) (.wait cd) v⟩)) (hc : t'.1.val = c) (hsq : sq = .cta ∨ sq = .cluster) (hld : ld t.1 = ld c)
    (lead : Bool) (hs : ∀ sm w v, W.H.ev a = .own t (t, i) 0 (.acc ⟨mb k c o, .rmw sm (.mb x z) w v⟩) → sm = semA lead ∧ (lead = false → t.1.val = c)) (hl : lead = true → sq = .cluster)
    (hb : W.H.Before a q) (hR : W.H.MorallyStrong a q → W.H.Obs a q ∧ (W.H.rel a → W.H.acq q → W.H.Sync a q)) : Heard W t i c o (.mb x z) a i0 q ∧ (lead = false → W.H.rel a) := by
  have hcq : W.H.ctaOf q = (k.κ.val, c) := by rw [cta_own hq, hc]
  have hlq : W.H.cluOf q = (k.κ.val, ld c) := by rw [clu_own hq, hc]
  rcases h.upd with ⟨e, sm, w', v', h6, -⟩ | ⟨v', h6⟩
  · obtain ⟨rfl, h7⟩ := hs _ _ _ h6
    have hms : W.H.MorallyStrong a q := by
      refine .of_acc h6 hq (.inr ⟨?_, ?_⟩)
      · cases lead
        · have : W.H.ctaOf a = (k.κ.val, c) := by rw [cta_own h6, h7 rfl]
          change W.H.ev a = .own t (t, i) 0 (.acc ⟨mb k c o, .rmw (.strong (.relaxed, .release) .cta) (.mb x z) w' v'⟩) at h6
          simp [ScopeIncludes, scope?, acc?, h6, Op.scope?, this, hcq]
        · have : W.H.cluOf a = (k.κ.val, ld c) := by rw [clu_own h6, hld]
          change W.H.ev a = .own t (t, i) 0 (.acc ⟨mb k c o, .rmw (.strong (.relaxed, .relaxed) .cluster) (.mb x z) w' v'⟩) at h6
          simp [ScopeIncludes, scope?, acc?, h6, Op.scope?, this, hlq]
      · rcases hsq with rfl | rfl
        · cases lead
          · have : W.H.ctaOf a = (k.κ.val, c) := by rw [cta_own h6, h7 rfl]
            simp [ScopeIncludes, scope?, acc?, hq, Op.scope?, this, hcq]
          · cases hl rfl
        · have : W.H.cluOf a = (k.κ.val, ld c) := by rw [clu_own h6, hld]
          simp [ScopeIncludes, scope?, acc?, hq, Op.scope?, this, hlq]
    obtain ⟨r1, r2⟩ := hR hms
    refine ⟨⟨h, hb, r1, r2⟩, fun hl => ?_⟩
    subst hl
    change W.H.ev a = .own t (t, i) 0 (.acc ⟨mb k c o, .rmw (.strong (.relaxed, .release) .cta) (.mb x z) w' v'⟩) at h6
    simp [Exec.rel, Exec.acc?, h6, Op.rel]
  · obtain ⟨j, y, hroot⟩ := h.root
    have hca : W.H.ctaOf a = (k.κ.val, c) := cta_unit h6 hroot (show (Access.signal (mb k c o) (.mb x z) v' : Access Loc W.E .unit).fp = _ from mb_cons)
    have hms : W.H.MorallyStrong a q := by
      refine ⟨.inr ⟨?_, ?_⟩, ?_, fun _ _ => ⟨fun l => by simp [Exec.In, Exec.fp, h6, hq, Access.signal, Ev.fp], .inl (by simp only [Exec.address, h6, hq]; rfl)⟩⟩
      · simp [ScopeIncludes, scope?, acc?, h6, Access.signal, Op.scope?, cluOf, hca, hcq]
      · rcases hsq with rfl | rfl <;> simp [ScopeIncludes, scope?, acc?, hq, Op.scope?, cluOf, hca, hcq]
      · rw [proxy_own hq (by simp)]; simp [Exec.proxy, h6, Access.signal, Op.obj, Op.operand?, Upd.obj]
    obtain ⟨r1, r2⟩ := hR hms
    exact ⟨⟨h, hb, r1, r2⟩, fun _ => by simp [Exec.rel, Exec.acc?, h6, Access.signal, Op.rel]⟩

theorem acq_wait {t' : Thread k} {i' : Nat} {q : W.E} {l : List Loc} {sq : Scope} {cd : Cond} {v : Val} (hq : W.H.ev q = .own t' (t', i') 1 (.acc ⟨l, .read (.strong .acquire sq) (.wait cd) v⟩)) : W.H.acq q := by simp [Exec.acq, Exec.acc?, hq, Op.acq]

/-- The one access of a record. -/
theorem rec_sem {t : Thread k} {i : Nat} {a : W.E} {rc : Rec} (hr : (W.runs t)[i]? = some rc) {x y : Access Loc Empty .thread} (ha : W.H.ev a = .own t (t, i) 0 (.acc x)) (hrc : rc = ⟨[[.acc y]], []⟩) : x = y := by
  obtain ⟨i', n, rc', h1, h2, h3⟩ := own_pos ha
  cases h1
  obtain rfl := Option.some.inj (hr.symm.trans h2)
  rw [hrc] at h3
  match n, h3 with
  | 0, h3 => cases h3; rfl
  | n + 1, h3 => simp at h3
theorem rec_none {t : Thread k} {i : Nat} {a : W.E} {rc : Rec} (hr : (W.runs t)[i]? = some rc) {x : Access Loc Empty .thread} (ha : W.H.ev a = .own t (t, i) 0 (.acc x)) (hrc : ∀ st ∈ rc.own, ∀ e ∈ st, ∃ c, e = .issue c) : False := by
  obtain ⟨i', n, rc', h1, h2, h3⟩ := own_pos ha
  cases h1
  obtain rfl := Option.some.inj (hr.symm.trans h2)
  obtain ⟨st, h4, h5⟩ := Option.bind_eq_some_iff.1 h3
  obtain ⟨c, h6⟩ := hrc st (List.mem_of_getElem? h4) _ (List.mem_of_getElem? h5)
  cases h6

/-- **A thread's wait at a stage is the plan's.** -/
theorem stage_is {t : Thread k} {i : Nat} {q : W.E} {x : Access Loc Empty .thread} (hq : W.H.ev q = .own t (t, i) 1 (.acc x)) (hw : 4 ≤ wp t ∧ wp t ≤ 6) (hpc : W.pc t i ∈ stLs (wp t) (rk t)) :
    ∃ o sc v, (W.pc t i, decide (wp t = 6), o, sc) ∈ waitL ∧ (1288 ≤ W.pc t i → o = .acquire) ∧ x = ⟨mb k t.1 (SW.off ⟨decide (wp t = 6), t.1, stp W t i % 6⟩), .read (.strong o sc) (.wait (.parity (lapW (wp t) (stp W t i) % 2 == 0))) v⟩ ∧ (stageP W).wait ⟨decide (wp t = 6), t.1, stp W t i % 6⟩ (lapW (wp t) (stp W t i)) q := by
  have hil : i < (W.runs t).length := by obtain ⟨i', n, rc, h1, h2, -⟩ := own_pos hq; cases h1; exact (List.getElem?_eq_some_iff.1 h2).1
  have hr := List.getElem?_eq_getElem hil
  obtain ⟨o, sc, h4, h5⟩ := waits_in hw (rk_lt t) _ hpc
  obtain ⟨-, u0, u1, h6⟩ := stage_wait h4 hil (past_of hq) rfl hr (valid_of_ev hq (by simp) hr)
  have e1 : (stp W t i / 6 + if decide (wp t = 6) = true then 1 else 0) = lapW (wp t) (stp W t i) := by unfold lapW; split <;> simp_all
  rw [e1] at h6
  obtain ⟨i', n, rc, h1, h2, h3⟩ := own_pos hq
  cases h1
  obtain rfl := Option.some.inj (hr.symm.trans h2)
  rw [h6] at h3
  have hx : x = ⟨mb k t.1 (SW.off ⟨decide (wp t = 6), t.1, stp W t i % 6⟩), .read (.strong o sc) (.wait (.parity (lapW (wp t) (stp W t i) % 2 == 0))) u1⟩ := by
    match n, h3 with
    | 0, h3 => cases h3; rfl
    | n + 1, h3 => simp at h3
  refine ⟨o, sc, u1, h4, h5, hx, ?_⟩
  rw [hx] at hq
  have hs : stp W t i % 6 < 6 := Nat.mod_lt _ (by decide)
  by_cases h : wp t = 6
  · have ed : decide (wp t = 6) = true := decide_eq_true h
    rw [ed] at hq ⊢
    exact wait_full.2 ⟨hs, t, i, _, o, sc, u1, hil, rfl, hpc, rfl, rfl, ⟨h, by simp [lapW, h]⟩, hq⟩
  · have ed : decide (wp t = 6) = false := decide_eq_false h
    rw [ed] at hq ⊢
    exact wait_empty.2 ⟨hs, t, i, _, o, sc, u1, hil, rfl, hpc, rfl, rfl, ⟨by omega, by simp [lapW, h]⟩, hq⟩

theorem _root_.Lachesis.MegaMoeEightGpus.wait_scopes : (∀ x ∈ waitL, x.2.2.2 = .cta ∨ x.2.2.2 = .cluster) ∧ (∀ x ∈ waitL, x.2.1 = false → x.2.2.2 = .cluster) ∧ ∀ x ∈ waitL, x.1 = 2181 ∨ x.1 = 2280 → x.2.2.2 = .cluster := by decide

/-- **Who has waited for a full stage has heard all that fill it.** The matrix unit's lane (`rk t = 0`) or the relay's (`rk t = 1`), at its wait for step `g`; and so of each earlier step `g'` of that stage. For each kind `j` of update (`fullL`) there is a lane `u`, the one its warp elected, whose record `iu` at the line has made it: both loaders' of the same block, kinds 0, 1, 3 to 6, and the wait synchronizes with these; and for the matrix unit the second block's relay, kind 2, whose arrival is relaxed: the wait only observes it, and orders nothing by it. -/
theorem full_heard (TN : Sums W) {t : Thread k} {i g g' j : Nat} {q : W.E} {fp : List Loc} {sm : Strength Rd} {cd : Cond} {v : Val} (hq : W.H.ev q = .own t (t, i) 1 (.acc ⟨fp, .read sm (.wait cd) v⟩)) (hw : wp t = 6) (hpc : W.pc t i ∈ stLs 6 (rk t)) (hg : stp W t i = g)
    (hg' : g' ≤ g) (hs : g' % 6 = g % 6) (hj : j < 7) (h2 : j = 2 → rk t = 0) :
    ∃ (u : Thread k) (iu : Nat) (x : Upd) (a i0 : W.E), iu < (W.runs u).length ∧ W.Past u iu ∧ (W.pc u iu, j) ∈ fullL ∧ stp W u iu = g' + 1 ∧ (if j = 2 then rk u = 1 ∧ ld u.1 = t.1.val else u.1 = t.1) ∧ wp u = (if j = 2 then 6 else if j = 0 ∨ j = 3 ∨ j = 4 then 4 else 5) ∧
      Heard W u iu t.1 (229472 + 8 * (g' % 6)) x a i0 q ∧ (j ≠ 2 → W.H.rel a ∧ W.H.Sync a q) := by
  obtain ⟨o, sc, v', k1, k2, k3, k4⟩ := stage_is hq ⟨by omega, by omega⟩ (by rw [hw]; exact hpc)
  rw [k3] at hq
  rw [hw, hg] at k4 hq
  rw [show decide (6 = 6) = true from rfl, show lapW 6 g = g / 6 + 1 from rfl] at k4 hq
  have hrt : t.1.val % 2 = rk t := rfl
  obtain ⟨a, h1, h3, h4⟩ := (((stage_ruled TN).good W.ha q).wait k4).reached (g' / 6) (by omega) (if t.1.val % 2 = 0 ∨ j < 2 then j else j - 1) (by
    simp only [stageP, ite_true, Mode.slots]
    by_cases hc : t.1.val % 2 = 0
    · simp only [hc, true_or, ite_true, List.length_cons, List.length_nil]; omega
    · simp only [hc, false_or, ite_false, List.length_cons, List.length_nil]; split <;> omega)
  obtain ⟨-, u, iu, j', i0, hp, hi, hx, hgu, ⟨hc, hjj⟩, hh⟩ := arr_full.1 h1
  have hj' : j' = j := by
    by_cases hc2 : t.1.val % 2 = 0
    · simpa only [hc2, true_or, ite_true] using hjj.symm
    · have a1 : j ≠ 2 := fun h => hc2 (h2 h)
      have a2 : j' ≠ 2 := fun h => by rw [ite_eq_left h] at hc; apply hc2; rw [hc.2]; unfold ld; omega
      simp only [hc2, false_or] at hjj
      split at hjj <;> split at hjj <;> omega
  subst hj'
  have hgs : 6 * (g' / 6) + g % 6 = g' := by omega
  rw [hgs] at hgu hh
  obtain ⟨-, -, hwu, -⟩ := full_role hx hi hp rfl
  have hr := List.getElem?_eq_getElem hi
  obtain ⟨x, z, hu⟩ := updOf_mb W t.1 g' j'
  have hhx := hh
  rw [hu] at hh
  have hld : ld u.1 = ld t.1 := by split at hc <;> [(rw [hc.2]; unfold ld; omega); rw [hc]]
  obtain ⟨h5, h6⟩ := heard_mk hh hq rfl (wait_scopes.1 _ k1) hld (Nat.beq j' 2) (fun sm w v he => by
    rcases full_rec TN hx hi hp rfl hgu hr (hit_valid hh hr) with ⟨sem, u', ⟨-, hsem⟩, hrc⟩ | ⟨-, a1, a2, rest, u', hrc, -⟩
    · have := rec_sem hr he hrc
      have this := rmw_sem this
      refine ⟨this.trans hsem, fun h => ?_⟩
      rw [beq_dec, decide_eq_false_iff_not] at h
      rw [ite_eq_right h] at hc; exact hc
    · exact (rec_none hr he (by rw [hrc]; intro st hst e he; rw [List.mem_singleton.1 hst] at he; exact ⟨_, List.mem_singleton.1 he⟩)).elim) (fun h => by
    have h7 := h2 (Nat.beq_eq.mp h)
    rw [h7] at hpc
    have : W.pc t i ∈ [2181, 2280] := hpc
    exact wait_scopes.2.2 _ k1 (by simpa using this)) h3 h4
  rw [show g % 6 = g' % 6 from hs.symm] at h5
  refine ⟨u, iu, _, a, i0, hi, hp, hx, hgu, ?_, hwu, h5, fun h => ?_⟩
  · split at hc
    · rename_i h; rw [ite_eq_left h]; exact ⟨hc.1, hc.2.symm⟩
    · rename_i h; rw [ite_eq_right h]; exact Fin.ext hc
  · have h8 := h6 (by rw [beq_dec]; exact decide_eq_false h)
    refine ⟨h8, h5.sync h8 ?_⟩
    have : 1288 ≤ W.pc t i := by
      have : ∀ r < 2, ∀ p ∈ stLs 6 r, 1288 ≤ p := by decide
      exact this _ (rk_lt t) _ hpc
    rw [k2 this] at hq
    exact acq_wait hq

/-- **Who has waited for an empty stage has heard the matrix unit's signal that its last work on it is done**, and, in the second block, the relay's arrival after it. A loader's lane at its wait for step `g`, for each earlier step `g'` of that stage: so of `g - 6`, if `g` is not below 6; at a wait for one of the first six steps nothing. The last six waits of the tokens' loader (lines 1233 to 1283) are relaxed: they come after the signals, and order nothing by them. -/
theorem empty_heard (TN : Sums W) {t : Thread k} {i g g' : Nat} {q : W.E} {fp : List Loc} {sm : Strength Rd} {cd : Cond} {v : Val} (hq : W.H.ev q = .own t (t, i) 1 (.acc ⟨fp, .read sm (.wait cd) v⟩)) (hw : wp t = 4 ∨ wp t = 5) (hpc : W.pc t i ∈ stLs (wp t) (rk t)) (hg : stp W t i = g)
    (hg' : g' < g) (hs : g' % 6 = g % 6) :
    (∃ (u : Thread k) (iu : Nat) (a i0 : W.E), iu < (W.runs u).length ∧ W.Past u iu ∧ (W.pc u iu = 2255 ∨ W.pc u iu = 2352) ∧ stp W u iu = g' + 1 ∧ rk u = 0 ∧ ld u.1 = ld t.1 ∧ wp u = 6 ∧
      Heard W u iu t.1 (229520 + 8 * (g' % 6)) (.mb 1 0) a i0 q ∧ W.H.rel a ∧ (1288 ≤ W.pc t i → W.H.Sync a q)) ∧
    (rk t = 1 → ∃ (u : Thread k) (iu : Nat) (a : W.E), iu < (W.runs u).length ∧ W.Past u iu ∧ W.pc u iu ∈ [2533, 2560, 2587, 2614] ∧ stp W u iu = g' + 1 ∧ u.1 = t.1 ∧ wp u = 6 ∧
      Heard W u iu t.1 (229520 + 8 * (g' % 6)) (.mb 1 0) a a q ∧ W.H.rel a ∧ (1288 ≤ W.pc t i → W.H.Sync a q)) := by
  obtain ⟨o, sc, v', k1, k2, k3, k4⟩ := stage_is hq ⟨by omega, by omega⟩ hpc
  have h6 : wp t ≠ 6 := by omega
  rw [k3] at hq
  rw [hg, decide_eq_false h6, show lapW (wp t) g = g / 6 by unfold lapW; rw [ite_eq_right h6]] at k4 hq
  rw [decide_eq_false h6] at k1
  -- for either seat
  have go : ∀ p < 1 + rk t, ∃ (u : Thread k) (iu : Nat) (a i0 : W.E), iu < (W.runs u).length ∧ W.Past u iu ∧ (W.pc u iu, p) ∈ emptyL ∧ stp W u iu = g' + 1 ∧ rk u = p ∧ ld u.1 = ld t.1 ∧ (p ≠ 0 → u.1 = t.1) ∧ wp u = 6 ∧ (W.H.ev a = W.H.ev i0 ∨ p = 0) ∧ (p = 1 → a = i0) ∧
      Heard W u iu t.1 (229520 + 8 * (g' % 6)) (.mb 1 0) a i0 q ∧ W.H.rel a ∧ (1288 ≤ W.pc t i → W.H.Sync a q) := fun p hp2 => by
    have hrt : t.1.val % 2 = rk t := rfl
    have hr2 := rk_lt t
    obtain ⟨a, h1, h3, h4⟩ := (((stage_ruled TN).good W.ha q).wait k4).reached (g' / 6) (by omega) p (by
      simp only [stageP, Bool.false_eq_true, ite_false, Mode.slots]
      split <;> simp only [List.length_cons, List.length_nil] <;> omega)
    obtain ⟨-, u, iu, j', i0, hp, hi, hx, hgu, ⟨hc, rfl⟩, hh⟩ := arr_empty.1 h1
    have hgs : 6 * (g' / 6) + g % 6 = g' := by omega
    rw [hgs] at hgu
    obtain ⟨-, hpl, hwu, hru, hku⟩ := empty_role hx hi hp rfl
    have hr := List.getElem?_eq_getElem hi
    have hld : ld u.1 = ld t.1 := by split at hc <;> [exact hc.2; rw [hc.2]]
    have hhu := hh
    have shape : p = 0 ∧ (∀ st ∈ (W.runs u)[iu].own, ∀ e ∈ st, ∃ c, e = .issue c) ∨ p = 1 ∧ ∃ fp y w v, (W.runs u)[iu] = ⟨[[.acc ⟨fp, .rmw (semA false) y w v⟩]], []⟩ := by
      rcases hku with ⟨rfl, hk⟩ | ⟨rfl, hk⟩
      · left
        obtain ⟨-, a0, h5, h6⟩ := place_at hpl hi hp rfl
        simp only [Bool.false_eq_true, ite_false] at h6
        obtain ⟨u0, u1, hrc⟩ := signals (p := W.pc u iu) (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) hi hp rfl hr (hit_valid hh hr) h5 h6 (by unfold smBytes; omega) (by omega)
        exact ⟨rfl, by rw [hrc]; intro st hst e he; rw [List.mem_singleton.1 hst] at he; simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at he; exact ⟨_, he⟩⟩
      · right
        obtain ⟨sem, sp, y', a', tx, vt, u', -, -, -, h8⟩ := stage_arr (List.mem_cons_of_mem _ hk) hi hp rfl hr (hit_valid hh hr)
        exact ⟨rfl, _, _, _, _, h8⟩
    obtain ⟨h5, h6⟩ := heard_mk hh hq rfl (wait_scopes.1 _ k1) hld false (fun sm w v he => by
      rcases shape with ⟨-, h⟩ | ⟨rfl, fp', y, w', v', h⟩
      · exact (rec_none hr he h).elim
      · have := rec_sem hr he h
        have this := rmw_sem this
        exact ⟨this, fun _ => by rw [ite_eq_right (by decide)] at hc; exact hc.2⟩) (fun h => by cases h) h3 h4
    rw [show g % 6 = g' % 6 from hs.symm] at h5
    have h8 := h6 rfl
    have ho : p = 1 → a = i0 := fun h => by
      rcases shape with ⟨h', -⟩ | ⟨-, fp', y, w', v', h'⟩
      · omega
      · rcases hh.upd with ⟨e, -⟩ | ⟨v', h9⟩
        · exact e
        · obtain ⟨-, h10, -⟩ := hit_issue hh (e0 := i0) (by simp [Exec.issueOf, h9]) hr
          rw [h'] at h10; exact absurd rfl h10
    refine ⟨u, iu, a, i0, hi, hp, hx, hgu, hru, hld, fun h => ?_, hwu, ?_, ho, h5, h8, fun h9 => h5.sync h8 ?_⟩
    · rw [ite_eq_right h] at hc; exact Fin.ext hc.2
    · rcases hku with ⟨h, -⟩ | ⟨h, -⟩ <;> [exact .inr h; (left; rw [ho h])]
    · rw [k2 h9] at hq; exact acq_wait hq
  constructor
  · obtain ⟨u, iu, a, i0, h1, h2, h3, h4, h5, h6', -, h7, -, -, h8⟩ := go 0 (by omega)
    exact ⟨u, iu, a, i0, h1, h2, (by decide : ∀ y ∈ emptyL, y.2 = 0 → y.1 = 2255 ∨ y.1 = 2352) _ h3 rfl, h4, h5, h6', h7, h8⟩
  · intro hrt
    obtain ⟨u, iu, a, i0, h1, h2, h3, h4, -, -, h6', h7, -, h9, h8⟩ := go 1 (by omega)
    obtain rfl := h9 rfl
    exact ⟨u, iu, a, h1, h2, (by decide : ∀ y ∈ emptyL, y.2 = 1 → y.1 ∈ [2533, 2560, 2587, 2614]) _ h3 rfl, h4, h6' (by decide), h7, h8⟩

/-- **A wait for an accumulator is the plan's.** -/
theorem acc_isw {t : Thread k} {i : Nat} {q : W.E} {x : Access Loc Empty .thread} (hq : W.H.ev q = .own t (t, i) 1 (.acc x)) :
    (W.pc t i = 3458 → ∃ n v, rnd W t i = n + 1 ∧ x = ⟨mb k t.1 (229568 + 8 * (n % 2)), .read (.strong .acquire .cta) (.wait (.parity ((n / 2 + 1) % 2 == 0))) v⟩ ∧ (accP W).wait ⟨true, t.1, n % 2⟩ (n / 2 + 1) q) ∧
    (W.pc t i = 2138 ∨ W.pc t i = 2389 → ∃ n v, (W.pc t i = 2138 ∧ rnd W t i = n + 1 ∨ W.pc t i = 2389 ∧ rnd W t i = n) ∧ x = ⟨mb k t.1 (229584 + 8 * (n % 2)), .read (.strong .relaxed .cluster) (.wait (.parity (n / 2 % 2 == 0))) v⟩ ∧ (accP W).wait ⟨false, t.1, n % 2⟩ (n / 2) q) := by
  have hil : i < (W.runs t).length := by obtain ⟨i', n, rc, h1, h2, -⟩ := own_pos hq; cases h1; exact (List.getElem?_eq_some_iff.1 h2).1
  have hr := List.getElem?_eq_getElem hil
  obtain ⟨w1, w2⟩ := acc_wait hil (past_of hq) hr (valid_of_ev hq (by simp) hr)
  obtain ⟨i', m, rc, h1, h2, h3⟩ := own_pos hq
  cases h1
  obtain rfl := Option.some.inj (hr.symm.trans h2)
  have pick : ∀ {st : List (Ev Loc)} {y : Access Loc Empty .thread}, (W.runs t)[i] = ⟨[st, [.acc y]], []⟩ → x = y := fun {st y} h => by
    rw [h] at h3
    match m, h3 with
    | 0, h3 => cases h3; rfl
    | m + 1, h3 => simp at h3
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨n, u0, u1, h4, h5⟩ := w1 h
    have hx := pick h5
    rw [hx] at hq
    exact ⟨n, u1, h4, hx, acc_wfull.2 ⟨by omega, t, i, n, _, _, u1, hil, rfl, rfl, ⟨h, h4, rfl⟩, hq⟩⟩
  · obtain ⟨n, u0, u1, h4, h5⟩ := w2 h
    have hx := pick h5
    rw [hx] at hq
    exact ⟨n, u1, h4, hx, acc_wempty.2 ⟨by omega, t, i, n, _, _, u1, hil, rfl, rfl, ⟨h4, rfl⟩, hq⟩⟩

/-- **Who has waited for a full accumulator**, a lane of the epilogue at line 3458 in round `n`, has heard, of each round `n'` of that accumulator up to `n`, the matrix unit's signal that the round's last work is done, line 2364, and its block's tokens' loader at the round's end, line 1442; and the wait synchronizes with both. -/
theorem tfull_heard (TN : Sums W) {t : Thread k} {i n n' : Nat} {q : W.E} {fp : List Loc} {sm : Strength Rd} {cd : Cond} {v : Val} (hq : W.H.ev q = .own t (t, i) 1 (.acc ⟨fp, .read sm (.wait cd) v⟩)) (hpc : W.pc t i = 3458) (hn : rnd W t i = n + 1)
    (hn' : n' ≤ n) (hs : n' % 2 = n % 2) :
    (∃ (u : Thread k) (iu : Nat) (a i0 : W.E), iu < (W.runs u).length ∧ W.Past u iu ∧ W.pc u iu = 2364 ∧ rnd W u iu = n' + 1 ∧ stp W u iu = begins W u.1 (n' + 1) ∧ rk u = 0 ∧ ld u.1 = ld t.1 ∧ wp u = 6 ∧
      Heard W u iu t.1 (229568 + 8 * (n' % 2)) (.mb 1 0) a i0 q ∧ W.H.rel a ∧ W.H.Sync a q) ∧
    ∃ (u : Thread k) (iu : Nat) (a : W.E), iu < (W.runs u).length ∧ W.Past u iu ∧ W.pc u iu = 1442 ∧ rnd W u iu = n' + 1 ∧ stp W u iu = begins W u.1 (n' + 1) ∧ u.1 = t.1 ∧ wp u = 4 ∧
      Heard W u iu t.1 (229568 + 8 * (n' % 2)) (.mb 1 0) a a q ∧ W.H.rel a ∧ W.H.Sync a q := by
  obtain ⟨n0, v', k1, k2, k3⟩ := (acc_isw hq).1 hpc
  obtain rfl : n0 = n := by omega
  rw [k2] at hq
  have hacq := acq_wait hq
  have hr3 := ((acc_ruled TN).good W.ha q).wait k3 |>.reached (n' / 2) (by omega)
  constructor
  · obtain ⟨a, h1, h3, h4⟩ := hr3 0 (by simp [accP, Mode.slots])
    obtain ⟨-, u, iu, i0, hp, hi, hru, hk, hh⟩ := acc_full.1 h1
    obtain ⟨g1, g2, -⟩ := hk.resolve_right fun h => by omega
    have hw := last_wp g1 hi hp
    have hr := List.getElem?_eq_getElem hi
    obtain ⟨-, m, u0, u1, e1, e2, hrc⟩ := last_rec g1 hi hp hr (hit_valid hh hr)
    obtain ⟨h5, h6⟩ := heard_mk hh hq rfl (.inl rfl) g2 false (fun sm w v he => (rec_none hr he (by rw [hrc]; intro st hst e he; rw [List.mem_singleton.1 hst] at he; simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at he; exact ⟨_, he⟩)).elim) (fun h => by cases h) h3 h4
    rw [show n0 % 2 = n' % 2 from hs.symm] at h5
    exact ⟨u, iu, a, i0, hi, hp, g1, by omega, by rw [e2, show m = n' by omega], hw.2, g2, hw.1, h5, h6 rfl, h5.sync (h6 rfl) hacq⟩
  · obtain ⟨a, h1, h3, h4⟩ := hr3 1 (by simp [accP, Mode.slots])
    obtain ⟨-, u, iu, i0, hp, hi, hru, hk, hh⟩ := acc_full.1 h1
    obtain ⟨g1, g2, -⟩ := hk.resolve_left fun h => by omega
    have hw := done_wp g1 hi hp
    have hr := List.getElem?_eq_getElem hi
    obtain ⟨-, m, u0, e1, hrc⟩ := done_rec g1 hi hp hr (hit_valid hh hr)
    have h9 : stp W u iu = begins W u.1 (rnd W u iu) := stands (s := .over) ⟨by omega, by omega⟩ hi.le hp (by rw [g1]; decide) (by rw [hw, g1]; rfl)
    rw [show rnd W u iu = n' + 1 by omega] at h9
    obtain ⟨h5, h6⟩ := heard_mk hh hq rfl (.inl rfl) (by rw [g2]) false (fun sm w v he => by
      have := rec_sem hr he hrc
      have this := rmw_sem this
      exact ⟨this, fun _ => g2⟩) (fun h => by cases h) h3 h4
    rw [show n0 % 2 = n' % 2 from hs.symm] at h5
    obtain rfl : a = i0 := by
      rcases hh.upd with ⟨e, -⟩ | ⟨v', h9⟩
      · exact e
      · obtain ⟨-, h10, -⟩ := hit_issue hh (e0 := i0) (by simp [Exec.issueOf, h9]) hr
        rw [hrc] at h10; exact absurd rfl h10
    exact ⟨u, iu, a, hi, hp, g1, by omega, h9, Fin.ext g2, hw, h5, h6 rfl, h5.sync (h6 rfl) hacq⟩

/-- **Who has waited for an empty accumulator**, a lane of the matrix unit at line 2138 in round `n`, or at line 2389 when its next round would be the one before `n` (`rnd W t i = n`), has come after each lane `u` of the pair's epilogues gave it back, in each round `n'` of that accumulator before `n`. The arrivals and the wait are relaxed: it observes them, and nothing is ordered by them alone. -/
theorem tempty_heard (TN : Sums W) {t : Thread k} {i n n' : Nat} {q : W.E} {fp : List Loc} {sm : Strength Rd} {cd : Cond} {v : Val} (hq : W.H.ev q = .own t (t, i) 1 (.acc ⟨fp, .read sm (.wait cd) v⟩)) (hpc : W.pc t i = 2138 ∧ rnd W t i = n + 1 ∨ W.pc t i = 2389 ∧ rnd W t i = n)
    (hn' : n' < n) (hs : n' % 2 = n % 2) {u : Thread k} (hu : 8 ≤ wp u) (hc : ld u.1 = ld t.1) :
    ∃ (iu : Nat) (a : W.E), iu < (W.runs u).length ∧ W.Past u iu ∧ W.pc u iu ∈ backL ∧ rnd W u iu = n' + 1 ∧ Heard W u iu t.1 (229584 + 8 * (n' % 2)) (.mb 1 0) a a q := by
  obtain ⟨n0, v', k1, k2, k3⟩ := (acc_isw hq).2 (hpc.imp And.left And.left)
  obtain rfl : n0 = n := by omega
  rw [k2] at hq
  obtain ⟨a, h1, h3, h4⟩ := ((acc_ruled TN).good W.ha q).wait k3 |>.reached (n' / 2) (by omega) (seatE u) (by simpa [accP, Mode.slots] using seatE_lt W hu)
  obtain ⟨-, u', iu, i0, hp, hi, hru, ⟨g1, g2, g3⟩, hh⟩ := acc_empty.1 h1
  obtain rfl := seatE_inj W hu (back_wp g1 hi hp) (by rw [g2, hc, ← g2]; unfold ld; omega) g3
  have hr := List.getElem?_eq_getElem hi
  obtain ⟨-, m, u0, e1, hrc⟩ := back_rec g1 hi hp hr (hit_valid hh hr)
  obtain ⟨h5, -⟩ := heard_mk hh hq rfl (.inr rfl) hc true (fun sm w v he => by
    have := rec_sem hr he hrc
    have this := rmw_sem this
    exact ⟨this, fun h => by cases h⟩) (fun _ => rfl) h3 h4
  rw [show n0 % 2 = n' % 2 from hs.symm] at h5
  obtain rfl : a = i0 := by
    rcases hh.upd with ⟨e, -⟩ | ⟨v', h9⟩
    · exact e
    · obtain ⟨-, h10, -⟩ := hit_issue hh (e0 := i0) (by simp [Exec.issueOf, h9]) hr
      rw [hrc] at h10; exact absurd rfl h10
  exact ⟨iu, a, hi, hp, g1, by omega, h5⟩

/-! ## Each update is in its phase's window -/

theorem upd_writes {a : W.E} (h : W.H.mbUpdate a) : W.H.Writes a ∧ ¬W.H.IsInit a ∧ ∀ {t : Thread k} {r : k.Th × Nat} {j : Nat} {l : List Loc} {n : MbCount}, W.H.ev a ≠ .own t r j (.acc ⟨l, .fresh n⟩) := by
  have key : ∃ (p : Perf) (s : Strength (Rd × Wr)) (u : Upd) (b : Option (Use p)) (v : Val), W.H.acc? a = some ⟨p, .rmw s u b v⟩ := by
    rcases h with ⟨arr, tx, h⟩ | h <;> (unfold Exec.upd? at h; split at h <;> [exact ⟨_, _, _, _, _, ‹_›⟩; cases h])
  obtain ⟨p, s, u, b, v, h1⟩ := key
  refine ⟨?_, ?_, fun he => ?_⟩
  · unfold Exec.Writes; split
    · trivial
    · rw [h1]; simp [Op.writes]
  · rintro ⟨l, v, he⟩; simp [Exec.acc?, he] at h1
  · simp [Exec.acc?, he] at h1; obtain ⟨rfl, h1⟩ := h1; cases h1

/-- **Every update of these words is in its phase's window**, as `UnwaitedPhase` asks. -/
theorem stage_window (TN : Sums W) {a : W.E} {c o : Nat} (hl : W.H.In a (sm k c o)) (h1 : 229472 ≤ o) (h2 : o < 229600) (hmb : W.H.mbUpdate a) (hp : (W.H.rv a).phase ≥ 1) :
    ∃ q, (∃ x ∈ W.H.acc? q, x.2.query ∧ x.2.answers) ∧ W.H.SameFp q a ∧ (W.H.rv q).phase = (W.H.rv a).phase ∧ W.H.BaseOrBefore q a ∧ ¬∃ s l f, W.H.rf s l q ∧ ¬W.H.Reads f ∧ W.H.co s f ∧ W.H.co f a := by
  obtain ⟨hw, hi, hf⟩ := upd_writes hmb
  by_cases h3 : o < 229568
  · obtain ⟨w, hwc, hws, hwo⟩ : ∃ w : SW, w.c = c ∧ w.s < 6 ∧ w.off ≤ o ∧ o < w.off + 8 := by
      by_cases h4 : o < 229520
      · exact ⟨⟨true, c, (o - 229472) / 8⟩, rfl, by simp only; omega, by unfold SW.off; simp only [ite_true]; omega⟩
      · exact ⟨⟨false, c, (o - 229520) / 8⟩, rfl, by simp only; omega, by unfold SW.off; simp only [Bool.false_eq_true, ite_false]; omega⟩
    subst hwc
    rcases stage_hit TN hws hl hwo hi hw with ⟨_, _, _, _, _, _, -, -, -, -, -, h⟩ | h
    · exact absurd h hf
    · exact (stage_ruled TN).in_window W.ha h hmb hp
  · obtain ⟨w, hwc, hws, hwo⟩ : ∃ w : SW, w.c = c ∧ w.s < 2 ∧ w.offA ≤ o ∧ o < w.offA + 8 := by
      by_cases h4 : o < 229584
      · exact ⟨⟨true, c, (o - 229568) / 8⟩, rfl, by simp only; omega, by unfold SW.offA; simp only [ite_true]; omega⟩
      · exact ⟨⟨false, c, (o - 229584) / 8⟩, rfl, by simp only; omega, by unfold SW.offA; simp only [Bool.false_eq_true, ite_false]; omega⟩
    subst hwc
    rcases acc_hit hws hl hwo hi hw with ⟨_, _, _, _, _, _, -, -, -, -, -, h⟩ | h
    · exact absurd h hf
    · exact (acc_ruled TN).in_window W.ha h hmb hp
end World
end Lachesis.MegaMoeEightGpus
