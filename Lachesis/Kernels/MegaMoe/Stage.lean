import Kernels.MegaMoe.StageZ
import Kernels.MegaMoe.Places

/-! # The rings of the matrix work: what a returned wait has heard

The plans and their words are in `StageP.lean`: `stageP` for the stages, `accP` for the accumulators, `Heard`. Here is what they give, said by lines, steps and rounds. -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World Exec.Ring2

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C}

/-- Where in its round a thread is: in the lines from the first to the second, the number of the third counts the round's steps that are over, and the fourth how many more it has waited for. -/
def inL : List (Nat × Nat × Nat × Nat) := [(1472, 1501, 123809, 0), (1501, 1534, 123809, 1), (1753, 1760, 128418, 0), (1760, 1799, 128418, 1), (1799, 1839, 128418, 2), (1839, 1879, 128418, 3), (1879, 1916, 128418, 4),
  (2130, 2136, 132001, 0), (2136, 2235, 132001, 1), (2235, 2330, 132001, 2), (2468, 2474, 135840, 0), (2474, 2501, 135840, 1), (2501, 2528, 135840, 2), (2528, 2555, 135840, 3), (2555, 2579, 135840, 4)]
/-- The lines of a loop outside its round's steps: those after them, and the wait for the next task. -/
def outL : List (Nat × Nat) := [(1372, 1378), (1534, 1555), (1555, 1558), (1681, 1687), (1941, 1946), (2061, 2067), (2348, 2351), (2439, 2445)]
/-- And those before them. -/
def preL : List (Nat × Nat) := [(1378, 1472), (1687, 1753), (2067, 2130), (2445, 2468)]

/-- A loop's lines behind its wait for a task. -/
def workL (w r : Nat) : List (Nat × Nat) := bif Nat.beq w 4 then [(1378, 1555)] else bif Nat.beq w 5 then [(1687, 1917)] else bif Nat.beq r 0 then [(1941, 2061), (2067, 2331)] else [(2348, 2439), (2445, 2580)]
theorem works_ok : domOk 1377 (workL 4 0) = true ∧ domOk 1686 (workL 5 0) = true ∧ domOk 2066 (workL 6 0) = true ∧ domOk 2444 (workL 6 1) = true := by decide +kernel
theorem inL_ok : (inL.all fun (a, b, v, x) => (List.range (b - a)).all fun j => Nat.ble 24 (a + j) && (List.range 16).all fun w => (List.range 2).all fun r => !(roleAt (a + j)).testBit (2 * w + r) || (Nat.ble 4 w && Nat.ble w 6 && match standAt (walkOf w r).T (a + j) with
    | some (.by_ vs R d) => within (workL w r) (a + j) && Nat.beq d x && vs.any (Nat.beq v) && (R.all fun y => Nat.ble (y + x) 16) && (!Nat.beq v 128418 || (vs.any (Nat.beq 128417) && R.all fun y => Nat.beq (y % 4) 0)) && (!Nat.beq v 132001 || (vs.any (Nat.beq 132002) && R.all fun y => Nat.beq (y % 2) 0)) && (!Nat.beq v 135840 || R.all fun y => Nat.beq (y % 4) 0)
    | some .dead => true
    | _ => false)) = true := by decide +kernel
/-- Where the table says how many of the round's steps are over: `J`. -/
def sideOk (l : List (Nat × Nat)) (J : Nat) : Bool := l.all fun (a, b) => (List.range (b - a)).all fun j => Nat.ble 24 (a + j) && (List.range 16).all fun w => (List.range 2).all fun r => !(roleAt (a + j)).testBit (2 * w + r) || (Nat.ble 4 w && Nat.ble w 6 && match standAt (walkOf w r).T (a + j) with
    | some (.is J') => Nat.beq J' J
    | _ => false)
theorem outL_ok : sideOk outL 16 = true := by decide +kernel
theorem preL_ok : sideOk preL 0 = true := by decide +kernel

namespace World
theorem at_edge {l : List (Nat × Nat)} {J : Nat} (ok : sideOk l J = true) {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (h : within l (W.pc t i) = true) : stp W t i + 16 = 16 * rnd W t i + J := by
  obtain ⟨⟨a, b⟩, h1, h2⟩ := List.any_eq_true.1 h
  simp only [Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq] at h2
  have h3 := List.all_eq_true.1 (List.all_eq_true.1 ok _ h1) (W.pc t i - a) (List.mem_range.2 (by omega))
  rw [show a + (W.pc t i - a) = W.pc t i by omega, Bool.and_eq_true, ble_dec, decide_eq_true_eq] at h3
  have h4 := List.all_eq_true.1 (List.all_eq_true.1 h3.2 (wp t) (List.mem_range.2 (W.wp_lt t))) (rk t) (List.mem_range.2 (rk_lt t))
  rw [role hi hp h3.1, Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.and_eq_true, ble_dec, ble_dec, decide_eq_true_eq, decide_eq_true_eq] at h4
  obtain ⟨hw, h5⟩ := h4
  split at h5
  · rename_i hs
    obtain ⟨J2, h6, h7⟩ := stands hw hi hp hs
    rw [Nat.beq_eq] at h5; subst h5; rw [← h6]; exact h7
  · cases h5

/-- **Every task has 16 steps**, so no thread comes to the lines for what is left over from fours or from pairs. -/
theorem no_rest {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) : within [(1558, 1681), (1946, 2061), (2215, 2222), (2351, 2439)] (W.pc t i) = false := by
  exact rest_no hi hp

/-- **A thread's steps by its rounds.** -/
theorem step_in {t : Thread k} {i a b v x : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hx : (a, b, v, x) ∈ inL) (ha : a ≤ W.pc t i) (hb : W.pc t i < b) :
    ∃ n, rnd W t i = n + 1 ∧ stp W t i = 16 * n + W.ρ t i v + x ∧ W.ρ t i v + x ≤ 16 ∧ (v = 128418 → 4 ∣ W.ρ t i v ∧ W.ρ t i 128417 = W.ρ t i v) ∧ (v = 132001 → 2 ∣ W.ρ t i v ∧ W.ρ t i 132002 = W.ρ t i v) ∧ (v = 135840 → 4 ∣ W.ρ t i v) := by
  have h := List.all_eq_true.1 inL_ok _ hx
  simp only at h
  have h := List.all_eq_true.1 h (W.pc t i - a) (List.mem_range.2 (by omega))
  rw [show a + (W.pc t i - a) = W.pc t i by omega, Bool.and_eq_true, ble_dec, decide_eq_true_eq] at h
  have h1 := List.all_eq_true.1 (List.all_eq_true.1 h.2 (wp t) (List.mem_range.2 (W.wp_lt t))) (rk t) (List.mem_range.2 (rk_lt t))
  rw [role hi hp h.1, Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.and_eq_true, ble_dec, ble_dec, decide_eq_true_eq, decide_eq_true_eq] at h1
  obtain ⟨hw, h2⟩ := h1
  split at h2
  rotate_left
  · rename_i hs; exact (stands hw hi hp hs).choose_spec.1.elim
  · cases h2
  rename_i vs R x' hs
  obtain ⟨J, ⟨y, h3, h4, rfl⟩, h5⟩ := stands hw hi hp hs
  simp only [Bool.and_eq_true, Nat.beq_eq, List.all_eq_true, ble_dec, blt_dec, decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true', beq_dec, decide_eq_false_iff_not] at h2
  obtain ⟨⟨⟨⟨⟨⟨h0, rfl⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩ := h2
  have hpos : 0 < rnd W t i := by
    have : domOk (lp t).K (workL (wp t) (rk t)) = true := of_loops (P := fun w r => domOk (lpOf w r).K (workL w r) = true) ⟨works_ok.1, works_ok.1, works_ok.2.1, works_ok.2.1, works_ok.2.2.1, works_ok.2.2.2⟩ hw (rk_lt t)
    exact (W.way t).dom this hi.le h0 ((W.way t).pc_lt hi)
  have ev : ∀ {u}, vs.any (Nat.beq u) = true → W.ρ t i u = y := fun {u} h => by
    obtain ⟨u', g1, g2⟩ := List.any_eq_true.1 h
    rw [Nat.beq_eq] at g2; exact g2 ▸ h4 u' g1
  have e := ev h6
  have g1 := h7 y h3
  refine ⟨rnd W t i - 1, by omega, by rw [e]; omega, by rw [e]; exact g1, fun hv => ?_, fun hv => ?_, fun hv => ?_⟩
  · obtain ⟨g3, g4⟩ := h8.resolve_left fun h => h hv
    rw [e]; exact ⟨Nat.dvd_of_mod_eq_zero (g4 y h3), ev g3⟩
  · obtain ⟨g3, g4⟩ := h9.resolve_left fun h => h hv
    rw [e]; exact ⟨Nat.dvd_of_mod_eq_zero (g4 y h3), ev g3⟩
  · rw [e]; exact Nat.dvd_of_mod_eq_zero (h10.resolve_left (fun h => h hv) y h3)
theorem step_out {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (h : within outL (W.pc t i) = true) : stp W t i = 16 * rnd W t i := by
  have := (at_edge outL_ok hi hp h); omega
theorem step_pre {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (h : within preL (W.pc t i) = true) : stp W t i + 16 = 16 * rnd W t i := by
  have := (at_edge preL_ok hi hp h); omega

/-- The plan of the stages is kept. -/
theorem stage_rules (W : World k d C) : (stageP W).Rules W.H := stage_ruled (told_all_right W)
/-- And that of the accumulators. -/
theorem acc_rules (W : World k d C) : (accP W).Rules W.H := acc_ruled (told_all_right W)

/-- **Who has waited for a full stage has heard all that fill it.** The matrix unit's lane (`rk t = 0`) or the relay's (`rk t = 1`), at its wait for step `g`; and so of each earlier step `g'` of that stage. For each kind `j` of update (`fullL`) there is a lane `u`, the one its warp elected, whose record `iu` at the line has made it: both loaders' of the same block, kinds 0, 1, 3 to 6, and the wait synchronizes with these; and for the matrix unit the second block's relay, kind 2, whose arrival is relaxed: the wait only observes it, and orders nothing by it. -/
theorem full_heard {t : Thread k} {i g g' j : Nat} {q : W.E} {fp : List Loc} {sm : Strength Rd} {cd : Cond} {v : Val} (hq : W.H.ev q = .own t (t, i) 1 (.acc ⟨fp, .read sm (.wait cd) v⟩)) (hw : wp t = 6) (hpc : W.pc t i ∈ stLs 6 (rk t)) (hg : stp W t i = g)
    (hg' : g' ≤ g) (hs : g' % 5 = g % 5) (hj : j < 7) (h2 : j = 2 → rk t = 0) :
    ∃ (u : Thread k) (iu : Nat) (x : Upd) (a i0 : W.E), iu < (W.runs u).length ∧ W.Past u iu ∧ (W.pc u iu, j) ∈ fullL ∧ stp W u iu = g' + 1 ∧ (if j = 2 then rk u = 1 ∧ ld u.1 = t.1.val else u.1 = t.1) ∧ wp u = (if j = 2 then 6 else if j = 0 ∨ j = 3 ∨ j = 4 then 4 else 5) ∧
      Heard W u iu t.1 (205664 + 8 * (g' % 5)) x a i0 q ∧ (j ≠ 2 → W.H.rel a ∧ W.H.Sync a q) := full_told (told_all_right W) hq hw hpc hg hg' hs hj h2

/-- **Who has waited for an empty stage has heard the matrix unit's signal that its last work on it is done**, and, in the second block, the relay's arrival after it. A loader's lane at its wait for step `g`, for each earlier step `g'` of that stage: so of `g - 5`, if `g` is not below 5; at a wait for one of the first five steps nothing. The last five waits of the tokens' loader (lines 5879 to 5919) are relaxed: they come after the signals, and order nothing by them. -/
theorem empty_heard {t : Thread k} {i g g' : Nat} {q : W.E} {fp : List Loc} {sm : Strength Rd} {cd : Cond} {v : Val} (hq : W.H.ev q = .own t (t, i) 1 (.acc ⟨fp, .read sm (.wait cd) v⟩)) (hw : wp t = 4 ∨ wp t = 5) (hpc : W.pc t i ∈ stLs (wp t) (rk t)) (hg : stp W t i = g)
    (hg' : g' < g) (hs : g' % 5 = g % 5) :
    (∃ (u : Thread k) (iu : Nat) (a i0 : W.E), iu < (W.runs u).length ∧ W.Past u iu ∧ (W.pc u iu = 2209 ∨ W.pc u iu = 2306) ∧ stp W u iu = g' + 1 ∧ rk u = 0 ∧ ld u.1 = ld t.1 ∧ wp u = 6 ∧
      Heard W u iu t.1 (205704 + 8 * (g' % 5)) (.mb 1 0) a i0 q ∧ W.H.rel a ∧ (W.pc t i < 5873 → W.H.Sync a q)) ∧
    (rk t = 1 → ∃ (u : Thread k) (iu : Nat) (a : W.E), iu < (W.runs u).length ∧ W.Past u iu ∧ W.pc u iu ∈ [2487, 2514, 2541, 2568] ∧ stp W u iu = g' + 1 ∧ u.1 = t.1 ∧ wp u = 6 ∧
      Heard W u iu t.1 (205704 + 8 * (g' % 5)) (.mb 1 0) a a q ∧ W.H.rel a ∧ (W.pc t i < 5873 → W.H.Sync a q)) := empty_told (told_all_right W) hq hw hpc hg hg' hs

/-- **Who has waited for a full accumulator**, a lane of the epilogue at line 2940 in round `n`, has heard, of each round `n'` of that accumulator up to `n`, the matrix unit's signal that the round's last work is done, line 2318, and its block's tokens' loader at the round's end, line 1547; and the wait synchronizes with both. -/
theorem tfull_heard {t : Thread k} {i n n' : Nat} {q : W.E} {fp : List Loc} {sm : Strength Rd} {cd : Cond} {v : Val} (hq : W.H.ev q = .own t (t, i) 1 (.acc ⟨fp, .read sm (.wait cd) v⟩)) (hpc : W.pc t i = 2940) (hn : rnd W t i = n + 1)
    (hn' : n' ≤ n) (hs : n' % 2 = n % 2) :
    (∃ (u : Thread k) (iu : Nat) (a i0 : W.E), iu < (W.runs u).length ∧ W.Past u iu ∧ W.pc u iu = 2318 ∧ rnd W u iu = n' + 1 ∧ stp W u iu = 16 * n' + 16 ∧ rk u = 0 ∧ ld u.1 = ld t.1 ∧ wp u = 6 ∧
      Heard W u iu t.1 (205744 + 8 * (n' % 2)) (.mb 1 0) a i0 q ∧ W.H.rel a ∧ W.H.Sync a q) ∧
    ∃ (u : Thread k) (iu : Nat) (a : W.E), iu < (W.runs u).length ∧ W.Past u iu ∧ W.pc u iu = 1547 ∧ rnd W u iu = n' + 1 ∧ stp W u iu = 16 * n' + 16 ∧ u.1 = t.1 ∧ wp u = 4 ∧
      Heard W u iu t.1 (205744 + 8 * (n' % 2)) (.mb 1 0) a a q ∧ W.H.rel a ∧ W.H.Sync a q := tfull_told (told_all_right W) hq hpc hn hn' hs

/-- **Who has waited for an empty accumulator**, a lane of the matrix unit at line 2096 in round `n`, or at line 2343 when its next round would be the one before `n` (`rnd W t i = n`), has come after each lane `u` of the pair's epilogues gave it back, in each round `n'` of that accumulator before `n`. The arrivals and the wait are relaxed: it observes them, and nothing is ordered by them alone. -/
theorem tempty_heard {t : Thread k} {i n n' : Nat} {q : W.E} {fp : List Loc} {sm : Strength Rd} {cd : Cond} {v : Val} (hq : W.H.ev q = .own t (t, i) 1 (.acc ⟨fp, .read sm (.wait cd) v⟩)) (hpc : W.pc t i = 2096 ∧ rnd W t i = n + 1 ∨ W.pc t i = 2343 ∧ rnd W t i = n)
    (hn' : n' < n) (hs : n' % 2 = n % 2) {u : Thread k} (hu : 8 ≤ wp u) (hc : ld u.1 = ld t.1) :
    ∃ (iu : Nat) (a : W.E), iu < (W.runs u).length ∧ W.Past u iu ∧ W.pc u iu ∈ backL ∧ rnd W u iu = n' + 1 ∧ Heard W u iu t.1 (205760 + 8 * (n' % 2)) (.mb 1 0) a a q := tempty_told (told_all_right W) hq hpc hn' hs hu hc

/-- **Every update of these words is in its phase's window**, as `UnwaitedPhase` asks. -/
theorem stage_window {a : W.E} {c o : Nat} (hl : W.H.In a (sm c o)) (h1 : 205664 ≤ o) (h2 : o < 205776) (hmb : W.H.mbUpdate a) (hp : (W.H.rv a).phase ≥ 1) :
    ∃ q, (∃ x ∈ W.H.acc? q, x.2.query ∧ x.2.answers) ∧ W.H.SameFp q a ∧ (W.H.rv q).phase = (W.H.rv a).phase ∧ W.H.BaseOrBefore q a ∧ ¬∃ s l f, W.H.rf s l q ∧ ¬W.H.Reads f ∧ W.H.co s f ∧ W.H.co f a := in_time (told_all_right W) hl h1 h2 hmb hp
end World
end Lachesis.MegaMoe
#print axioms Lachesis.MegaMoe.World.stage_rules
#print axioms Lachesis.MegaMoe.World.stage_window
#print axioms Lachesis.MegaMoe.World.full_heard
#print axioms Lachesis.MegaMoe.World.step_in
