import Kernels.MegaMoeEightGpus.LackS6

/-! # Nobody stops for good at a wait among the tasks

The least halt that is not at a gate, nor for the letter that a gate holds back, would lack something of a warp that halts earlier (`gates_only`): in a round of its pair before which the tasks were worth less (`Below`: a second product is worth its tile), or, that being equal, earlier in the pair's order (`lam`). So the schedulers are all at gates or done, and then the lowest gate is open (`no_gate`). -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World Arith

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C} {t u v w : Thread k} {i n iu iv iw : Nat}

/-- A step to which no thread comes. -/
def isDead : Option Stand → Bool
  | some .dead => true
  | _ => false
/-- The waits of a loop's warp among the tasks, but for the letter's. -/
def waitsOk (w r : Nat) : Bool := taskLs.all fun q => !(roleAt q).testBit (2 * w + r) || !(within (byeOf w r).D q || within (byeOf w r).S q) || (stLs w r).any (Nat.beq q) || isDead (standAt (walkOf w r).T q) || Nat.beq w 4 && [1342, 1348, 1387].any (Nat.beq q) || Nat.beq w 6 && Nat.beq r 0 && [2138, 2389].any (Nat.beq q)
theorem waits_work : ∀ w < 16, ∀ r < 2, 4 ≤ w → w ≤ 6 → waitsOk w r = true := by decide +kernel
theorem task_roles : (taskLs.all fun q => (List.range 16).all fun w => (List.range 2).all fun r => !(roleAt q).testBit (2 * w + r) || Nat.beq w 7 && Nat.beq r 0 || Nat.ble 4 w && !Nat.beq w 7) = true := by decide +kernel
theorem epi_out : ∀ w < 16, ∀ r < 2, 8 ≤ w → (taskLs.all fun q => !(roleAt q).testBit (2 * w + r) || !within (byeOf w r).S q) = true := by decide +kernel

/-- What a task counts in the order of the waits: a second product more than all that its tile's first products wait for. -/
def worth (kd b : Nat) : Nat := if kd = 2 then b + 2 else if kd = 4 then 1 else 0

namespace World
/-- The tasks that the pair of block `c` was told before round `m` are worth `H` at most. -/
def Below (W : World k C) (c m H : Nat) : Prop := ∀ n < m, ∀ c', ld c' = c → ∀ kd b s, W.Tasked c' n kd b s → worth kd b ≤ H
theorem Below.mono {c m m' H : Nat} (h : W.Below c m H) (hm : m' ≤ m) : W.Below c m' H := fun n hn => h n (by omega)

/-- The rounds of its pair that count for a thread that halts. -/
def mm (W : World k C) (t : Thread k) (i : Nat) : Nat := if wp t = 7 then (if W.pc t i = 3243 then W.tn t i + 1 else W.tn t i) else W.rnd t i
/-- Where a halt stands in its pair's order: a million to a round. -/
noncomputable def lam (W : World k C) (t : Thread k) (i : Nat) : Nat :=
  if wp t = 7 then 1000000 * W.mm t i else if W.pc t i = (lp t).K then 1000000 * W.rnd t i + 900000 else if 8 ≤ wp t then 1000000 * W.rnd t i + 800000 + W.pc t i
  else 1000000 * W.rnd t i + 10 * (W.stp t i - begins W t.1 (W.rnd t i - 1)) + if wp t = 6 then 2 - rk t else 0

theorem lam_epi (h : 8 ≤ wp t) (hk : W.pc t i ≠ (lp t).K) : W.lam t i = 1000000 * W.rnd t i + 800000 + W.pc t i := by
  unfold lam; rw [ite_eq_right (by omega), ite_eq_right hk, ite_eq_left h]
theorem lam_work (h : 4 ≤ wp t ∧ wp t ≤ 6) (hk : W.pc t i ≠ (lp t).K) : W.lam t i = 1000000 * W.rnd t i + 10 * (W.stp t i - begins W t.1 (W.rnd t i - 1)) + if wp t = 6 then 2 - rk t else 0 := by
  unfold lam; rw [ite_eq_right (by omega), ite_eq_right hk, ite_eq_right (by omega)]
theorem mm_con (h : Con t) : W.mm t i = W.rnd t i := by unfold mm; rw [ite_eq_right h.2]
/-- A warp's halt in its loop is before the next round's scheduler. -/
theorem lam_low (hc : Con u) (h1 : W.Real u iu) (h2 : W.InLoop u iu) : W.lam u iu ≤ 1000000 * W.rnd u iu + 900000 := by
  by_cases hk : W.pc u iu = (lp u).K
  · unfold lam; rw [ite_eq_right hc.2, ite_eq_left hk]
  by_cases h8 : 8 ≤ wp u
  · rw [lam_epi h8 hk]; have := (stand_lt (.inl h1.2)).2; omega
  · have h46 : 4 ≤ wp u ∧ wp u ≤ 6 := ⟨hc.1, by have := hc.2; omega⟩
    rw [lam_work h46 hk]
    rcases loop_step h46 h1 h2 with ⟨h, -⟩ | ⟨-, m, y, h3, -, -, h4, h5⟩
    · exact absurd h hk
    · have h6 : begins W u.1 (m + 1) = begins W u.1 m + lenAt W u.1 m := rfl
      have := len_two W u.1 m
      rw [h3, Nat.add_sub_cancel]
      split <;> omega

/-- **No scheduler stands at the gate of a round of which its pair has had the letter.** -/
theorem gate_unposted (S : W.Stuck) (hv : W.Rests v iv) (h7 : wp v = 7) (h0 : rk v = 0) (hg : W.pc v iv = 3089 ∨ W.pc v iv = 3092) {c y : Nat} (hc : ld c = v.1.val) (h : W.Posted c n 0 y) (hn : W.tn v iv = n) : False := by
  have T : Sums W := S.tot.toSums
  obtain ⟨w, iw, h⟩ := h
  have hm : Mate w v := ⟨Fin.ext (h.2.2.2.1.trans hc), h.2.2.2.2.1.trans h7.symm⟩
  by_cases hy : y = 0
  · -- the end: this lane's loop is over in all tickets that the gate's lane has heard too
    subst hy
    obtain ⟨-, T0, -, h2, ⟨hE, -⟩ | ⟨kd', b, s, h3⟩⟩ := told_is T h
    swap
    · have h4 := h3.words.kind
      have h5 := h3.is_.kinds
      have h2 : 0 = W.wordsAt w iw T0 0 := h2
      omega
    have hhome : home w = home v := by unfold home; rw [hm.1]
    have hR := hE.out.2.1
    obtain ⟨l0, x, e1, e2, e3, -⟩ := Arith.Rest.closed (home_lt w) hR
    have hs : W.Stands v iv := .inl hv
    have hin : x ∈ W.tickets v 1 iv := (sched_most S h7 h0 hs hm h.1.le h.2.1 1).subset (by rw [e1]; simp)
    obtain ⟨φ, x', a, l, -, hR', -⟩ := holding (fitE T v) (fun y hy => began (fitE T v) y (by have := hs.lt; omega)) hs.lt.le hs.past (inn.2 (by omega))
    obtain ⟨φ', l', d, -, D, Tn, e⟩ := hR'
    rw [e] at hin
    rw [hhome] at e3
    rcases List.mem_append.1 hin with h4 | h4
    · exact D.fresh (home_lt v) x h4 e2 e3
    · exact Tn.fresh (home_lt v) x h4 e3
  · exact gate_shut S hv h7 h0 hg hm h hy hn

/-- That a halt is one at a gate, or for the letter that its pair's gate holds back. -/
def Held (W : World k C) (t : Thread k) (i : Nat) : Prop := (wp t = 7 ∧ rk t = 0 ∧ (W.pc t i = 3089 ∨ W.pc t i = 3092)) ∨
  Con t ∧ W.pc t i = (lp t).K ∧ ∃ v iv, W.Rests v iv ∧ wp v = 7 ∧ rk v = 0 ∧ v.1.val = ld t.1 ∧ (W.pc v iv = 3089 ∨ W.pc v iv = 3092) ∧ W.tn v iv = W.rnd t i

theorem step_not (hw : 4 ≤ wp t ∧ wp t ≤ 6) (h : W.pc t i ∈ stLs (wp t) (rk t)) : W.pc t i ≠ (lp t).K := by
  exact (st_where hw (rk_lt t) _ h).2.2.1
theorem not_letters : 2138 ≠ (lpOf 6 0).K ∧ 2389 ≠ (lpOf 6 0).K := by decide

/-- **Who halts among the tasks halts at a gate, or for the letter that its pair's gate holds back.** -/
theorem gates_only (S : W.Stuck) : ∀ (H L : Nat) {t : Thread k} {i : Nat}, W.Real t i → W.Below (ld t.1) (W.mm t i) H → W.lam t i = L → W.Held t i := by
  have T : Sums W := S.tot.toSums
  have hld : ∀ x, ld (ld x) = ld x := fun x => by unfold ld; omega
  intro H
  induction H using Nat.strong_induction_on with
  | _ H ihH =>
  intro L
  induction L using Nat.strong_induction_on with
  | _ L ihL =>
  intro t i h hH hL
  -- an earlier halt of a hearing warp, in a round whose letter is posted, is none
  have no : ∀ {u iu}, W.Real u iu → Con u → ((∃ H' < H, W.Below (ld u.1) (W.rnd u iu) H') ∨ W.Below (ld u.1) (W.rnd u iu) H ∧ W.lam u iu < L) → (W.pc u iu = (lp u).K → ∃ c y, ld c = ld u.1 ∧ W.Posted c (W.rnd u iu) 0 y) → False := fun {u iu} hu hcu hlt hpo => by
    have : W.Held u iu := by
      rcases hlt with ⟨H', h1, h2⟩ | ⟨h1, h2⟩
      · exact ihH H' h1 _ hu (by rw [mm_con hcu]; exact h2) rfl
      · exact ihL _ h2 hu (by rw [mm_con hcu]; exact h1) rfl
    rcases this with ⟨h7, -⟩ | ⟨-, h2, v, iv, h3, h4, h5, h6, h8, h9⟩
    · exact hcu.2 h7
    · obtain ⟨c, y, hc, hy⟩ := hpo h2
      exact gate_unposted S h3 h4 h5 h8 (hc.trans h6.symm) hy h9
  -- nor is an earlier halt of a scheduler away from its gate
  have noS : ∀ {v iv}, W.Real v iv → wp v = 7 → W.pc v iv ≠ 3089 → W.pc v iv ≠ 3092 → ((∃ H' < H, W.Below (ld v.1) (W.mm v iv) H') ∨ W.Below (ld v.1) (W.mm v iv) H ∧ W.lam v iv < L) → False := fun {v iv} hv h7 n1 n2 hlt => by
    have : W.Held v iv := by
      rcases hlt with ⟨H', h1, h2⟩ | ⟨h1, h2⟩
      · exact ihH H' h1 _ hv h2 rfl
      · exact ihL _ h2 hv h1 rfl
    rcases this with ⟨-, -, h | h⟩ | ⟨h, -⟩
    · exact n1 h
    · exact n2 h
    · exact h.2 h7
  have hs : W.Stands t i := .inl h.2
  have hi := hs.lt
  have hp := hs.past
  have hro := role hi hp (stand_lt hs)
  have kinds : wp t = 7 ∧ rk t = 0 ∨ Con t := by
    have h1 := List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 task_roles _ h.1) (wp t) (List.mem_range.2 (W.wp_lt t))) (rk t) (List.mem_range.2 (rk_lt t))
    rw [hro] at h1
    simp only [Bool.not_true, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq, Bool.not_eq_true', ble_dec, decide_eq_true_eq, beq_dec, decide_eq_false_iff_not] at h1
    exact h1.imp_right fun h => ⟨h.1, h.2⟩
  rcases kinds with ⟨h7, h0⟩ | hc
  · -- a scheduler
    rcases sched_where S h7 h0 hs with ⟨hw, -⟩ | ⟨hw, -⟩ | hw
    · exfalso
      have hA : W.Awaits t i (W.mm t i) := by
        unfold mm; rw [ite_eq_left h7]
        rcases hw with hw | hw
        · rw [ite_eq_right ((by decide : ∀ p ∈ schedWaits, p ≠ 3243) _ hw)]; exact .inl ⟨hw, rfl⟩
        · rw [ite_eq_left hw]; exact .inr ⟨hw, rfl⟩
      obtain ⟨u, iu, g1, g2, g3, g4, g5⟩ := lack_free S h.2 hA
      have hlam : W.lam t i = 1000000 * W.mm t i := by unfold lam; rw [ite_eq_left h7]
      have hr : W.rnd u iu + 1 ≤ W.mm t i := by omega
      have hup := lam_low g3 g1 g2
      refine no g1 g3 (.inr ⟨by rw [g4]; exact hH.mono (by omega), ?_⟩) fun hk => ?_
      · rcases g5 with g5 | ⟨g5, g6, g7⟩
        · omega
        · rw [lam_epi g5 (by rw [g6, epi_lp g5]; decide)]; omega
      · have hlt : W.rnd u iu < W.tn t i := by
          rcases g5 with g5 | ⟨g5, g6, -⟩
          · unfold mm at g5; rw [ite_eq_left h7] at g5; split at g5 <;> omega
          · rw [g6, epi_lp g5] at hk; cases hk
        obtain ⟨kd, b, s, -, hT⟩ := turn_was_told T h7 h0 hi.le hp hlt (c := t.1.val) (by unfold rk at h0; unfold ld; omega)
        exact ⟨t.1.val, kd, g4.symm, hT.1⟩
    · exact .inl ⟨h7, h0, hw⟩
    · exfalso
      rcases hw with hw | hw <;> (have h1 := h.1; rw [hw] at h1; exact absurd h1 (by decide))
  -- a warp that hears tasks
  have hmm : W.mm t i = W.rnd t i := mm_con hc
  rw [hmm] at hH
  -- an earlier halt of the same pair, in no later a round
  have same : ∀ {u iu}, W.Real u iu → Con u → ld u.1 = ld t.1 → W.rnd u iu ≤ W.rnd t i → W.lam u iu < L → (W.pc u iu = (lp u).K → W.rnd u iu < W.rnd t i) → False := fun {u iu} hu hcu hl h5 h6 h8 =>
    no hu hcu (.inr ⟨by rw [hl]; exact hH.mono h5, h6⟩) fun hk => by
      obtain ⟨y, hy⟩ := heard_round S.toStopped hc hi.le hp (h8 hk)
      exact ⟨t.1, y, hl.symm, hy⟩
  -- a wait for a stage
  have stage : 4 ≤ wp t ∧ wp t ≤ 6 → W.pc t i ∈ stLs (wp t) (rk t) → False := fun h46 hst => by
    have hl := lam_work (W := W) h46 (step_not h46 hst)
    have fin : ∀ {u iu d}, W.Real u iu → W.InLoop u iu → 4 ≤ wp u ∧ wp u ≤ 6 → ld u.1 = ld t.1 → W.stp u iu + d ≤ W.stp t i → (if wp u = 6 then 2 - rk u else 0) < (if wp t = 6 then 2 - rk t else 0) + 10 * d → False := fun {u iu d} g1 g2 g3 g4 g5 g6 => by
      have hcu : Con u := ⟨g3.1, by omega⟩
      have hup := lam_low hcu g1 g2
      rcases no_later S g3 h46 g4 g1 g2 h.2 hst (by omega) with g7 | ⟨g7, g8, g9⟩
      · exact same g1 hcu g4 g7.le (by omega) fun _ => g7
      · have := g9 d g5
        refine same g1 hcu g4 g7.le ?_ fun hk => absurd hk g8
        rw [lam_work g3 g8, ← hL, hl, g7] at *
        omega
    by_cases h6 : wp t = 6
    · obtain ⟨u, iu, g1, g2, g3, g4, g5⟩ := lack_full S h.2 h6 hst
      have hr := rk_lt t
      rcases g3 with g3 | g3 | ⟨g3, g6, g7⟩
      · exact fin (d := 0) g1 g2 (by omega) g4 (by omega) (by rw [ite_eq_right (by omega), ite_eq_left h6]; omega)
      · exact fin (d := 0) g1 g2 (by omega) g4 (by omega) (by rw [ite_eq_right (by omega), ite_eq_left h6]; omega)
      · exact fin (d := 0) g1 g2 (by omega) g4 (by omega) (by rw [ite_eq_left g6, ite_eq_left h6, g7, g3]; decide)
    · obtain ⟨u, iu, g1, g2, g3, g4, g5⟩ := lack_empty S h.2 (by omega) hst
      exact fin (d := 6) g1 g2 (by omega) g4 g5 (by rw [ite_eq_left g3, ite_eq_right h6]; omega)
  -- a wait for an accumulator
  have acc : wp t = 6 → rk t = 0 → W.pc t i = 2138 ∨ W.pc t i = 2389 → 1 ≤ W.rnd t i → False := fun h6 hr0 hpc h1 => by
    have hne : W.pc t i ≠ (lp t).K := by unfold lp; rw [h6, hr0]; rcases hpc with h | h <;> rw [h]; exacts [not_letters.1, not_letters.2]
    have hl := lam_work (W := W) (by omega) hne
    obtain ⟨n, hn, hle⟩ : ∃ n, (W.pc t i = 2138 ∧ W.rnd t i = n + 1 ∨ W.pc t i = 2389 ∧ W.rnd t i = n) ∧ n ≤ W.rnd t i := by
      rcases hpc with hpc | hpc
      · exact ⟨W.rnd t i - 1, .inl ⟨hpc, by omega⟩, by omega⟩
      · exact ⟨_, .inr ⟨hpc, rfl⟩, le_rfl⟩
    obtain ⟨u, iu, g1, g2, g3, g4, g5⟩ := lack_acc S h.2 hn
    have hcu : Con u := ⟨by omega, by omega⟩
    have hup := lam_low hcu g1 g2
    exact same g1 hcu g4 (by omega) (by omega) fun _ => by omega
  rcases con_where S hc hs with ⟨hk, -⟩ | hr | ⟨hr, -, -⟩
  · -- for a letter
    have hlam : W.lam t i = 1000000 * W.rnd t i + 900000 := by unfold lam; rw [ite_eq_right hc.2, ite_eq_left hk]
    obtain ⟨v, iv, g1, g2, g3, g4, ⟨m, g5, g6⟩ | ⟨g5, g6⟩⟩ := lack_letter S h.2 hc hk rfl
    · exfalso
      have hpv : W.pc v iv ∈ schedWaits ∧ W.tn v iv = m ∨ W.pc v iv = 3243 ∧ W.tn v iv + 1 = m := g6
      have hmv : W.mm v iv = m := by
        unfold mm; rw [ite_eq_left g2]
        rcases hpv with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [ite_eq_right ((by decide : ∀ p ∈ schedWaits, p ≠ 3243) _ h1)]; exact h2
        · rw [ite_eq_left h1]; exact h2
      have hlv : W.lam v iv = 1000000 * m := by unfold lam; rw [ite_eq_left g2, hmv]
      obtain ⟨q1, q2, q3⟩ : W.pc v iv ∈ taskLs ∧ W.pc v iv ≠ 3089 ∧ W.pc v iv ≠ 3092 := by
        rcases hpv with ⟨h1, -⟩ | ⟨h1, -⟩
        · exact (by decide : ∀ p ∈ schedWaits, p ∈ taskLs ∧ p ≠ 3089 ∧ p ≠ 3092) _ h1
        · rw [h1]; decide
      exact noS ⟨q1, g1⟩ g2 q2 q3 (.inr ⟨by rw [g4, hld, hmv]; exact hH.mono g5, by omega⟩)
    · exact .inr ⟨hc, hk, v, iv, g1, g2, g3, g4, g5, g6⟩
  · -- behind its loop
    exfalso
    obtain ⟨j, m, -, -, -, -, hrn⟩ := heard_end hc hi hp hr
    by_cases h8 : 8 ≤ wp t
    · have h1 := List.all_eq_true.1 (epi_out _ (W.wp_lt t) _ (rk_lt t) h8) _ h.1
      rw [hro, hr] at h1; exact absurd h1 (by decide)
    have h46 : 4 ≤ wp t ∧ wp t ≤ 6 := ⟨hc.1, by have := hc.2; omega⟩
    have h1 := List.all_eq_true.1 (waits_work _ (W.wp_lt t) _ (rk_lt t) h46.1 h46.2) _ h.1
    rw [hro, hr] at h1
    simp only [Bool.not_true, Bool.false_or, Bool.or_true, Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq, List.any_eq_true] at h1
    rcases h1 with ((⟨q, q1, q2⟩ | h1) | ⟨h1, q, q1, q2⟩) | ⟨⟨h1, h2⟩, q, q1, q2⟩
    · exact stage h46 (q2 ▸ q1)
    · have hdd : standAt (walkOf (wp t) (rk t)).T (W.pc t i) = some .dead := by
        unfold isDead at h1; split at h1
        · assumption
        · cases h1
      exact stands h46 hi.le hp (stand_lt hs).2 hdd
    · rw [h1] at hr
      have : ∀ r < 2, ∀ q ∈ [1342, 1348, 1387], within (byeOf 4 r).S q = false := by decide
      rw [q2, this _ (rk_lt t) q q1] at hr; cases hr
    · exact acc h1 h2 (by simpa [q2] using q1) (by omega)
  · -- in its loop
    exfalso
    obtain ⟨n, y, hrn, hy, hpost⟩ := heard_task hc hi hp hr
    by_cases h8 : 8 ≤ wp t
    · have h65 := (stand_lt hs).2
      have key : ∀ {u iu}, W.Real u iu → W.InLoop u iu → 8 ≤ wp u → ld u.1 = ld t.1 → (W.rnd u iu < W.rnd t i ∨ W.rnd u iu = W.rnd t i ∧ W.pc u iu ≠ 3436 ∧ W.pc u iu < W.pc t i) → W.pc t i ≠ 3436 → False := fun {u iu} g1 g2 g3 g4 g5 hne => by
        have hcu : Con u := ⟨by omega, by omega⟩
        have hup := lam_low hcu g1 g2
        have hlt := lam_epi (W := W) h8 (i := i) (by rw [epi_lp h8]; exact hne)
        rcases g5 with g5 | ⟨g5, g6, g7⟩
        · exact same g1 hcu g4 g5.le (by omega) fun _ => g5
        · refine same g1 hcu g4 g5.le ?_ fun hk => absurd (hk.trans (epi_lp g3)) g6
          rw [lam_epi g3 (by rw [epi_lp g3]; exact g6)]; omega
      rcases (Epi.epi_bye _ (W.wp_lt t) _ (rk_lt t) h8).2 _ h.1 hr hro with hpc | hpc | hpc
      · obtain ⟨u, iu, g1, g2, g3, g4, g5⟩ := lack_products S h.2 hpc hrn
        have hlt := lam_epi (W := W) h8 (i := i) (by rw [epi_lp h8, hpc]; decide)
        have g3' : 4 ≤ wp u ∧ wp u ≤ 6 := by omega
        have hcu : Con u := ⟨g3'.1, by omega⟩
        have hup := lam_low hcu g1 g2
        have low : ∀ {a b : Nat}, begins W u.1 a < begins W u.1 b → a < b := fun {a b} h => by
          by_contra hge
          have : begins W u.1 b ≤ begins W u.1 a := steps_mono (by omega)
          omega
        rcases loop_step g3' g1 g2 with ⟨g6, g7⟩ | ⟨g6, m, y', g7, -, -, g8, g9⟩
        · have := low (a := W.rnd u iu) (b := n + 1) (by omega)
          exact same g1 hcu g4 (by omega) (by omega) fun _ => by omega
        · have := low (a := m) (b := n + 1) (by omega)
          have hk := not_letter hcu g6
          refine same g1 hcu g4 (by omega) ?_ fun h => absurd h hk
          rw [lam_work g3' hk]
          have h6 : begins W u.1 (m + 1) = begins W u.1 m + lenAt W u.1 m := rfl
          have := len_two W u.1 m
          rw [g7, Nat.add_sub_cancel]
          split <;> omega
      · exact no_3487 S h.2 hpc
      · obtain ⟨u, iu, g1, g2, g3, g4, g5⟩ := lack_bar S h hpc
        exact key g1 g2 g3 g4 g5 ((by decide : ∀ p ∈ Epi.barsE, p ≠ 3436) _ hpc)
    have h46 : 4 ≤ wp t ∧ wp t ≤ 6 := ⟨hc.1, by have := hc.2; omega⟩
    have h1 := List.all_eq_true.1 (waits_work _ (W.wp_lt t) _ (rk_lt t) h46.1 h46.2) _ h.1
    rw [hro, hr] at h1
    simp only [Bool.not_true, Bool.false_or, Bool.true_or, Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq, List.any_eq_true] at h1
    rcases h1 with ((⟨q, q1, q2⟩ | h1) | ⟨h1, q, q1, q2⟩) | ⟨⟨h1, h2⟩, q, q1, q2⟩
    · exact stage h46 (q2 ▸ q1)
    · have hdd : standAt (walkOf (wp t) (rk t)).T (W.pc t i) = some .dead := by
        unfold isDead at h1; split at h1
        · assumption
        · cases h1
      exact stands h46 hi.le hp (stand_lt hs).2 hdd
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at q1
      -- an epilogue of a round of the first kinds that is not through it
      have mark : ∀ {u iu n' kd b s' H'}, W.Real u iu → W.InLoop u iu → 8 ≤ wp u → W.Tasked u.1 n' kd b s' → (W.rnd u iu ≤ n' ∨ W.rnd u iu = n' + 1 ∧ W.pc u iu ≠ 3436) → H' < H → W.Below (ld u.1) (n' + 1) H' → False := fun {u iu n' kd b s' H'} g1 g2 g3 g4 g5 hH' hB => by
        refine no g1 ⟨by omega, by omega⟩ (.inl ⟨H', hH', hB.mono (by omega)⟩) fun hk => ?_
        have hle : W.rnd u iu ≤ n' := by
          rcases g5 with g5 | ⟨-, g5⟩
          · exact g5
          · exact absurd (hk.trans (epi_lp g3)) g5
        rcases Nat.lt_or_eq_of_le hle with g6 | g6
        · obtain ⟨kd', _, _, -, g7⟩ := posted_down T g4.1 g6 (c' := u.1) rfl
          exact ⟨u.1, kd', rfl, g7.1⟩
        · exact ⟨u.1, kd, rfl, by rw [g6]; exact g4.1⟩
      rcases q1 with rfl | rfl | rfl
      · exact no_1342 S h.2 q2
      · obtain ⟨m, b, s, g1, g2, g3⟩ := lack_count S h.2 q2
        have hH1 : 0 < H := hH m (by omega) t.1 rfl _ _ _ g2
        rcases g3 with ⟨u, iu, n', s', f1, f2, f3, f4, f5⟩ | ⟨v, iv, f1, f2, f3, f4⟩
        · refine mark f1 f2 f3 f4 f5 hH1 fun m hm c' hc' kd b0 s0 hT => ?_
          have h3 : phase kd ≤ 0 := by
            rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.1 hm) with h4 | rfl
            · obtain ⟨u1, iu1, h5⟩ := hT.1
              have hp' : W.Posted u.1 m 0 kd := by
                obtain ⟨kd1, b1, s1, -, h6⟩ := posted_down T f4.1 h4 (c' := u.1) rfl
                rw [post_pair T hT.1 h6.1 hc']; exact h6.1
              exact (job_order T hp' f4.1 h4).1
            · rw [post_pair T hT.1 f4.1 hc']; decide
          unfold worth; unfold phase at h3
          split
          · subst kd; simp at h3
          · split
            · subst kd; simp at h3
            · exact le_rfl
        · refine noS ⟨by rw [f4]; decide, f1⟩ f2 (by omega) (by omega) (.inl ⟨0, hH1, fun m _ c' hc' kd b0 s0 hT => ?_⟩)
          have hsv : W.Stands v iv := .inl f1
          by_cases hk0 : kd = 0
          · subst hk0; unfold worth; simp
          obtain ⟨w, iw, T0, e1, e2⟩ := task_at T hT hk0
          have hmw : Mate w v := ⟨Fin.ext (by have := e1.2.2.2.1; unfold rk at f3; unfold ld at this hc'; omega), e1.2.2.2.2.1.trans f2.symm⟩
          have hl0 : loopOf kd = 0 := by
            by_contra hl
            obtain ⟨l, x, a, e3, -⟩ := e2.ticket
            have e4 := sched_most S f2 f3 hsv hmw e1.1.le e1.2.1 (loopOf kd)
            have e5 : W.tickets v (loopOf kd) iv = [] := by
              have := (task_loop e2.is_.kinds).1
              rcases (show loopOf kd = 1 ∨ loopOf kd = 2 by omega) with h | h <;> rw [h]
              · exact (no_loop1 hsv.lt.le hsv.past (stand_lt hsv).2 (by rw [f4]; decide)).1
              · exact (no_loop2 hsv.lt.le hsv.past (stand_lt hsv).2 (by rw [f4]; decide)).1
            rw [e5, List.prefix_nil] at e4
            rw [e4] at e3; simp [goods] at e3
          rcases e2.is_.kinds with rfl | rfl | rfl | rfl <;> first | exact absurd hl0 (by decide) | (unfold worth; simp)
      · obtain ⟨m, b, s, g1, g2, u, iu, n', s', f1, f2, f3, f4, f5⟩ := lack_slice S h.2 q2
        have hH1 : b + 2 ≤ H := hH m (by omega) t.1 rfl _ _ _ g2
        refine mark f1 f2 f3 f4 f5 (H' := b + 1) (by omega) fun m hm c' hc' kd b0 s0 hT => ?_
        unfold worth
        split
        · subst kd; have := first_low S hT f4 hc' (by omega); omega
        · split <;> omega
    · exact acc h1 h2 (by simpa [q2] using q1) (by omega)

/-- **Nobody rests at a wait among the tasks.** -/
theorem no_task (S : W.Stuck) (hpc : W.pc t i ∈ taskLs) : ¬W.Rests t i := fun h => by
  have all : ∀ {t : Thread k} {i : Nat}, W.pc t i ∈ taskLs → W.Rests t i → W.Held t i := fun {t i} h1 h2 =>
    gates_only S 642 _ ⟨h1, h2⟩ (fun n _ c' _ kd b s hT => by
      unfold worth
      split
      · have := tile_low S.tot.toSums hT (by omega); omega
      · split <;> omega) rfl
  have gate : ∀ {v : Thread k} {iv : Nat}, W.pc v iv = 3089 ∨ W.pc v iv = 3092 → ¬W.Rests v iv := fun hg =>
    no_gate S (fun {v iv} h7 h0 hr => by
      rcases sched_where S h7 h0 (.inl hr) with ⟨hw, -⟩ | ⟨hw, -⟩ | hw
      · exfalso
        obtain ⟨q1, q2, q3⟩ : W.pc v iv ∈ taskLs ∧ W.pc v iv ≠ 3089 ∧ W.pc v iv ≠ 3092 := by
          rcases hw with h1 | h1
          · exact (by decide : ∀ p ∈ schedWaits, p ∈ taskLs ∧ p ≠ 3089 ∧ p ≠ 3092) _ h1
          · rw [h1]; decide
        rcases all q1 hr with ⟨-, -, h | h⟩ | ⟨h, -⟩
        · exact q2 h
        · exact q3 h
        · exact h.2 h7
      · omega
      · omega) hg
  rcases all hpc h with ⟨-, -, hg⟩ | ⟨-, -, v, iv, h1, -, -, -, h2, -⟩
  · exact gate hg h
  · exact gate h2 h1
end World
end Lachesis.MegaMoeEightGpus
