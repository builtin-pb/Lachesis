import Kernels.MegaMoe.Parts

/-! # Where in its task a lane of the epilogue is

The barriers of the epilogue's halves, 3 and 4, and that of all its warps, 2, are two clocks. A task ends at barrier 2; the lines in it have their number of passed barriers of the half. -/

namespace Lachesis.MegaMoe.Epi
open Lachesis.MegaMoe
open Front Flow Warp Exec World Exec.Ring

set_option maxRecDepth 100000

/-- The last line before a task's first. -/
def opens (p : Nat) : Bool := [2909, 4903, 5393].any (Nat.beq p)
/-- The lines of a task by the barriers of its half that lie before them in it; not those to which the rounds' ends lead, whose number depends on the rows. -/
def segT : List (Nat × Nat × Int) := [(2910, 2980, 0), (2985, 3428, 0), (3428, 3581, 1), (3581, 4064, 2), (4064, 4216, 3), (4216, 4703, 4), (4703, 4855, 5), (4855, 4899, 6), (4904, 4924, 0), (5394, 5395, 0), (4924, 4947, 0), (4952, 5051, 0), (5051, 5143, 1), (5143, 5197, 2), (5197, 5289, 3), (5289, 5347, 4), (5347, 5391, 5)]
def inB (L : List Nat) (p : Nat) : Bool := L.any (Nat.beq p)
theorem inB_iff {L : List Nat} {p : Nat} : inB L p = true ↔ p ∈ L := by
  unfold inB; rw [List.any_eq_true]
  exact ⟨fun ⟨x, h1, h2⟩ => (Nat.eq_of_beq_eq_true h2) ▸ h1, fun h => ⟨p, h, Nat.beq_refl p⟩⟩
def segOk (q : Nat) : Bool := match tab segT q with
  | none => true
  | some a => (match cutOf q with | some _ => predT q | none => [q - 1]).all fun p => (opens p && decide (a = 0)) || (!opens p && !inB (barLs 2) p && match tab segT p with | some b => decide (a = b + if inB wgLs p then 1 else 0) | none => false)
theorem seg_ok : ((List.range 2500).all fun j => segOk (2900 + j)) = true := by decide +kernel
theorem seg_dom : segT.all (fun (a, b, x) => Nat.ble 2900 a && Nat.ble b 5400 && decide (0 ≤ x)) = true := by decide
theorem seg_in {q : Nat} {a : Int} (h : tab segT q = some a) : 2900 ≤ q ∧ q < 5400 ∧ 0 ≤ a := by
  have key : ∀ l : List (Nat × Nat × Int), l.all (fun (a, b, x) => Nat.ble 2900 a && Nat.ble b 5400 && decide (0 ≤ x)) = true → tab l q = some a → 2900 ≤ q ∧ q < 5400 ∧ 0 ≤ a := by
    intro l; induction l with
    | nil => intro _ h; cases h
    | cons z l ih =>
      obtain ⟨u, v, x⟩ := z
      intro h1 h2
      simp only [List.all_cons, Bool.and_eq_true, ble_dec, decide_eq_true_eq] at h1
      simp only [tab] at h2
      cases h3 : (Nat.ble u q && Nat.blt q v) with
      | true =>
        rw [h3] at h2; cases h2
        simp only [Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq] at h3; omega
      | false => rw [h3] at h2; exact ih (by simp only [Bool.and_eq_true, ble_dec, decide_eq_true_eq]; exact h1.2) h2
  exact key _ seg_dom h
theorem seg_len {q : Nat} {a : Int} (h : tab segT q = some a) : q < len := by have := seg_in h; unfold len; omega

theorem cntL_step {L : List Nat} {st : Nat → State} {i : Nat} : cntL L st (i + 1) = cntL L st i + if (st i).pc ∈ L then 1 else 0 := rfl
theorem cntL_zero {L : List Nat} {st : Nat → State} : ∀ {i}, (∀ m < i, (st m).pc ∉ L) → cntL L st i = 0
  | 0, _ => rfl
  | i + 1, h => by rw [cntL_step, cntL_zero fun m hm => h m (by omega), ite_eq_right (h i (by omega))]
/-- A line at the count of a later visit to the list. -/
theorem cntL_le {L : List Nat} {st : Nat → State} {i j : Nat} (hi : (st i).pc ∈ L) (h : cntL L st j ≤ cntL L st i) : j ≤ i := by
  by_contra hc
  have := cntL_mono (L := L) (st := st) (show i + 1 ≤ j by omega)
  rw [cntL_step, ite_eq_left hi] at this; omega

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C}

/-- The barrier of a warp's half. -/
def wgb (t : Thread k) : Fin 16 := bif Nat.blt (wp t) 12 then 3 else 4
theorem wgb_ls (t : Thread k) : barLs (wgb t).val = wgLs := by unfold wgb; cases Nat.blt (wp t) 12 <;> rfl
theorem late_two {w : Nat} (h : 8 ≤ w ∧ w < 16) : w ∈ barW (2 : Fin 16).val := by
  change w ∈ [8, 9, 10, 11, 12, 13, 14, 15]; simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
theorem wgb_in {t : Thread k} (h : 8 ≤ wp t ∧ wp t < 16) : wp t ∈ barW (wgb t).val := by
  unfold wgb
  cases h1 : Nat.blt (wp t) 12 with
  | true => rw [blt_dec, decide_eq_true_eq] at h1; change wp t ∈ [8, 9, 10, 11]; simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
  | false => rw [blt_dec, decide_eq_false_iff_not] at h1; change wp t ∈ [12, 13, 14, 15]; simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
theorem wgb_eq {t u : Thread k} (h : (wp t - 8) / 4 = (wp u - 8) / 4) (h1 : 8 ≤ wp t ∧ wp t < 16) (h2 : 8 ≤ wp u ∧ wp u < 16) : wgb t = wgb u := by
  unfold wgb; rw [show Nat.blt (wp t) 12 = Nat.blt (wp u) 12 by rw [Bool.eq_iff_iff, blt_dec, blt_dec, decide_eq_true_eq, decide_eq_true_eq]; omega]


/-- A thread that has passed a barrier's line has waited there. -/
theorem bar_past {t : Thread k} {i n : Nat} {b : Fin 16} (hi : i ≤ (W.runs t).length) (hp : W.Past t i) (h1 : wp t ∈ barW b) (hc : n < cntL (barLs b) (W.st t) i) : ∃ i' < i, ∃ (u v : Val) (a q' : W.E), W.pc t i' ∈ barLs b ∧ cntL (barLs b) (W.st t) i' = n ∧ W.H.ev a = .own t (t, i') 2 (bArr t.1 b u) ∧ W.H.ev q' = .own t (t, i') 3 (bWait t.1 b u.phase v) ∧ (barP W).wait ⟨t.1, b⟩ (n + 1) q' := by
  obtain ⟨i', h2, h3, h4⟩ : ∃ i' < i, W.pc t i' ∈ barLs b ∧ cntL (barLs b) (W.st t) i' = n := by
    clear hi hp
    induction i with
    | zero => cases hc
    | succ i ih =>
      by_cases h : n < cntL (barLs b) (W.st t) i
      · obtain ⟨j, a, b, c⟩ := ih h; exact ⟨j, by omega, b, c⟩
      · rw [cntL_step] at hc
        by_cases h3 : (W.st t i).pc ∈ barLs b
        · rw [ite_eq_left h3] at hc; exact ⟨i, by omega, h3, by omega⟩
        · rw [ite_eq_right h3] at hc; omega
  have hi' : i' < (W.runs t).length := by omega
  have hr' := List.getElem?_eq_getElem hi'
  have hd : W.Done t i' := hp i' h2
  have hf := W.all_good hr' (by obtain ⟨-, hb, -⟩ := line_bar h3; change (line (W.st t i').pc).2.mask.isSome; generalize (line (W.st t i').pc).2 = l at hb; cases l <;> first | rfl | cases hb) hd (hp.mono h2.le)
  have hv : Valid (env k d t) (W.st t i') (W.runs t)[i'] (W.st t (i' + 1)) := by
    have N := W.nx hr'
    rcases N.next with hv | hf'
    · exact hv
    · exfalso; rw [(N.fails rfl hf').1] at hf; cases hf
  obtain ⟨u, v, g2, g3, -⟩ := bar_at hi' (hp.mono h2.le) h3 h1 hv hf
  obtain ⟨a, ha⟩ := hd ((own_of hr').2 (by rw [g2]; rfl) : ownAt W.runs t i' 2 0 = some (bArr t.1 b u))
  obtain ⟨q', hq'⟩ := hd ((own_of hr').2 (by rw [g3]; rfl) : ownAt W.runs t i' 3 0 = some (bWait t.1 b u.phase v))
  exact ⟨i', h2, u, v, a, q', h3, h4, ha, hq', t, i', n, u, v, a, rfl, hi', hp.mono h2.le, rfl, h3, h1, h4.symm, ha, hq'⟩

/-- **Two threads pass two barriers in one order**: none has passed more of the one and fewer of the other. -/
theorem clock {t u : Thread k} {b b' : Fin 16} {i i' : Nat} (hc : u.1.val = t.1.val) (h1 : wp t ∈ barW b) (h2 : wp u ∈ barW b) (h3 : wp t ∈ barW b') (h4 : wp u ∈ barW b') (hi : i ≤ (W.runs t).length) (hi' : i' ≤ (W.runs u).length) (hp : W.Past t i) (hp' : W.Past u i')
    (h : cntL (barLs b) (W.st u) i' < cntL (barLs b) (W.st t) i) : cntL (barLs b') (W.st u) i' ≤ cntL (barLs b') (W.st t) i := by
  by_contra hn
  obtain ⟨j, a1, _, _, _, q, -, -, -, a2, a3⟩ := bar_past hi hp h1 h
  obtain ⟨j', b1, _, _, _, q', -, -, -, b2, b3⟩ := bar_past hi' hp' h4 (by omega : cntL (barLs b') (W.st t) i < _)
  obtain ⟨m, _, a, -, -, c1, c2, c3, c4, -⟩ := bar_heard a3 (Nat.lt_succ_self _) hc h2
  obtain ⟨m', _, a', -, -, d1, d2, d3, d4, -⟩ := bar_heard b3 (Nat.lt_succ_self _) hc.symm h3
  have e1 : i' ≤ m := cntL_le c1 c2.ge
  have e2 : i ≤ m' := cntL_le d1 d2.ge
  have f1 := holds_ a2 d3 (by omega) (.inl ⟨rfl, _, _, _, _, _, rfl⟩)
  have f2 := holds_ b2 c3 (by omega) (.inl ⟨rfl, _, _, _, _, _, rfl⟩)
  exact W.ha.noThinAir a (((c4.trans f1).trans d4).trans f2)

/-- **Where a line of a task is**: the task's gate, and the barriers passed since. -/
theorem placed {t : Thread k} : ∀ {i : Nat} {a : Int}, i ≤ (W.runs t).length → tab segT (W.pc t i) = some a → ∃ s < i, opens (W.pc t s) = true ∧ cntL (barLs 2) (W.st t) i = cntL (barLs 2) (W.st t) (s + 1) ∧ (cntL wgLs (W.st t) i : Int) = cntL wgLs (W.st t) (s + 1) + a ∧ ∀ m, s < m → m < i → (tab segT (W.pc t m)).isSome := by
  intro i
  induction i with
  | zero => intro a _ h; have := (seg_in h).1; have h3 := (W.way t).pc0; change W.pc t 0 = 0 at h3; omega
  | succ i ih =>
    intro a hi h
    have hc := (W.way t).came (by omega) (seg_len h)
    have h1 := List.all_eq_true.1 seg_ok (W.pc t (i + 1) - 2900) (List.mem_range.2 (by have := seg_in h; omega))
    rw [show 2900 + (W.pc t (i + 1) - 2900) = W.pc t (i + 1) by have := seg_in h; omega] at h1
    unfold segOk at h1; rw [h] at h1
    have h2 := List.all_eq_true.1 h1 _ hc.2
    change (opens (W.pc t i) && _ || _) = true at h2
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h2
    rcases h2 with ⟨h2, rfl⟩ | ⟨⟨h2, h3⟩, h4⟩
    · exact ⟨i, Nat.lt_succ_self i, h2, rfl, by omega, fun m _ _ => by omega⟩
    · change (match tab segT (W.pc t i) with | some b => decide (a = b + if inB wgLs (W.pc t i) then 1 else 0) | none => false) = true at h4
      cases h5 : tab segT (W.pc t i) with
      | none => rw [h5] at h4; cases h4
      | some b =>
        rw [h5] at h4; simp only [decide_eq_true_eq] at h4
        obtain ⟨s, g1, g2, g3, g4, g5⟩ := ih (by omega) h5
        refine ⟨s, by omega, g2, ?_, ?_, fun m h6 h7 => ?_⟩
        · rw [cntL_step, g3, ite_eq_right]; · rfl
          · intro hm; rw [inB_iff.2 hm] at h3; cases h3
        · rw [cntL_step]; push_cast; rw [g4, h4]
          by_cases hm : W.pc t i ∈ wgLs
          · rw [ite_eq_left hm, ite_eq_left (inB_iff.2 hm)]; push_cast; ring
          · rw [ite_eq_right hm, ite_eq_right (by rw [inB_iff]; exact hm)]; push_cast; ring
        · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.1 h7) with h8 | rfl
          · exact g5 m h6 h8
          · rw [h5]; rfl

/-- The lines before the first task, closed under coming from. -/
def early : List (Nat × Nat) := [(0, 248), (1170, 1177), (1184, 1189), (2731, 2738), (2739, 2910)]
theorem early_ok : (early.all fun (a, b) => (List.range (b - a)).all fun j => Nat.beq (a + j) 0 || (match cutOf (a + j) with | some _ => predT (a + j) | none => [a + j - 1]).all (within early)) = true := by decide +kernel
theorem early_all {t : Thread k} : ∀ {i : Nat}, i ≤ (W.runs t).length → within early (W.pc t i) = true → ∀ m ≤ i, within early (W.pc t m) = true := by
  intro i
  induction i with
  | zero => intro _ h m hm; obtain rfl : m = 0 := by omega
            exact h
  | succ i ih =>
    intro hi h m hm
    rcases Nat.lt_or_eq_of_le hm with hm | rfl
    · refine ih (by omega) ?_ m (by omega)
      obtain ⟨⟨a, b⟩, h1, h2⟩ := List.any_eq_true.1 h
      simp only [Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq] at h2
      have h3 := List.all_eq_true.1 (List.all_eq_true.1 early_ok _ h1) (W.pc t (i + 1) - a) (List.mem_range.2 (by omega))
      rw [show a + (W.pc t (i + 1) - a) = W.pc t (i + 1) by omega, Bool.or_eq_true, beq_dec, decide_eq_true_eq] at h3
      have hl : W.pc t (i + 1) < len := by
        have : b ≤ 2910 := by revert h1; unfold early; simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false]; omega
        unfold len; omega
      have hc := (W.way t).came (by omega) hl
      rcases h3 with h3 | h3
      · have := hc.1; change 0 < W.pc t (i + 1) at this; omega
      · exact List.all_eq_true.1 h3 _ hc.2
    · exact h
theorem early_bars : (barLs 2 ++ wgLs).all (fun p => !within early p) = true := by decide

/-- **Two threads of a half start a task with as many of its barriers passed.** -/
theorem starts_le {t u : Thread k} {s s' : Nat} (hc : u.1.val = t.1.val) (hw : (wp t - 8) / 4 = (wp u - 8) / 4) (h1 : 8 ≤ wp t ∧ wp t < 16) (h2 : 8 ≤ wp u ∧ wp u < 16) (hs : s < (W.runs t).length) (hs' : s' < (W.runs u).length) (hp : W.Past t (s + 1)) (hp' : W.Past u (s' + 1))
    (hg : opens (W.pc t s) = true) (h : cntL (barLs 2) (W.st t) (s + 1) = cntL (barLs 2) (W.st u) (s' + 1)) : cntL wgLs (W.st t) (s + 1) ≤ cntL wgLs (W.st u) (s' + 1) := by
  have hcase : W.pc t s = 2909 ∨ W.pc t s ∈ barLs 2 := by
    simp only [opens, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true, Nat.beq_eq] at hg
    change _ ∨ W.pc t s ∈ [4903, 5393, 5406, 5419]; simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
  rcases hcase with hg | hg
  · have he := early_all (W := W) (t := t) (i := s) hs.le (by rw [hg]; decide)
    rw [cntL_zero (L := wgLs) fun m hm hx => ?_]
    · exact Nat.zero_le _
    · have := List.all_eq_true.1 early_bars _ (List.mem_append_right (barLs 2) hx)
      rw [he m (by omega)] at this; cases this
  · have e1 : cntL wgLs (W.st t) (s + 1) = cntL wgLs (W.st t) s := by
      rw [cntL_step, ite_eq_right]; · rfl
      · intro hx
        have : ∀ p ∈ barLs 2, p ∉ wgLs := by decide
        exact this _ hg hx
    rw [e1, ← wgb_ls t]
    refine clock (b := 2) (b' := wgb t) hc.symm (late_two h2) (late_two h1) (by rw [wgb_eq hw h1 h2]; exact wgb_in h2) (wgb_in h1) hs' hs.le hp' (hp.mono (Nat.le_succ s)) ?_
    rw [cntL_step, ite_eq_left (show (W.st t s).pc ∈ barLs 2 from hg)] at h
    change cntL (barLs 2) _ _ < cntL (barLs 2) _ _; omega

/-- **Two lines of one task, of threads of one half**, by the barriers passed. -/
theorem same_pos {t u : Thread k} {i i' : Nat} {a a' : Int} (hc : u.1.val = t.1.val) (hw : (wp t - 8) / 4 = (wp u - 8) / 4) (h1 : 8 ≤ wp t ∧ wp t < 16) (h2 : 8 ≤ wp u ∧ wp u < 16) (hi : i ≤ (W.runs t).length) (hi' : i' ≤ (W.runs u).length) (hp : W.Past t i) (hp' : W.Past u i')
    (ha : tab segT (W.pc t i) = some a) (ha' : tab segT (W.pc u i') = some a') (h : cntL (barLs 2) (W.st t) i = cntL (barLs 2) (W.st u) i') : (cntL wgLs (W.st t) i : Int) - a = cntL wgLs (W.st u) i' - a' := by
  obtain ⟨s, g1, g2, g3, g4, -⟩ := placed hi ha
  obtain ⟨s', f1, f2, f3, f4, -⟩ := placed hi' ha'
  have e : cntL (barLs 2) (W.st t) (s + 1) = cntL (barLs 2) (W.st u) (s' + 1) := by omega
  have := starts_le hc hw h1 h2 (by omega) (by omega) (hp.mono g1) (hp'.mono f1) g2 e
  have := starts_le hc.symm hw.symm h2 h1 (by omega) (by omega) (hp'.mono f1) (hp.mono g1) f2 e.symm
  omega

/-- **What is earlier in the epilogue is before**: a line of an earlier task, or of the same task and half before a barrier that the other is behind. -/
theorem later_in {t u : Thread k} {e1 e2 : W.E} {i1 j1 i2 j2 : Nat} {y1 y2 : Ev Loc} {a1 a2 : Int} (e1h : W.H.ev e1 = .own u (u, i1) j1 y1) (e2h : W.H.ev e2 = .own t (t, i2) j2 y2) (hc : u.1.val = t.1.val) (h1 : 8 ≤ wp t ∧ wp t < 16) (h2 : 8 ≤ wp u ∧ wp u < 16)
    (ha1 : tab segT (W.pc u i1) = some a1) (ha2 : tab segT (W.pc t i2) = some a2) (hn : W.pc u i1 ∉ wgLs) (hn2 : W.pc u i1 ∉ barLs 2) (c1 : W.H.tcgen05 e1 = false) (c2 : W.H.tcgen05 e2 = false)
    (h : cntL (barLs 2) (W.st u) i1 < cntL (barLs 2) (W.st t) i2 ∨ cntL (barLs 2) (W.st u) i1 = cntL (barLs 2) (W.st t) i2 ∧ (wp t - 8) / 4 = (wp u - 8) / 4 ∧ a1 < a2) : W.H.BasePath e1 e2 := by
  rcases h with h | ⟨h, hw, h3⟩
  · exact bar_cross (b := 2) e1h e2h hc (late_two h2) (late_two h1) hn2 h c1 c2
  · have il : ∀ {t : Thread k} {e : W.E} {i j y}, W.H.ev e = .own t (t, i) j y → i ≤ (W.runs t).length := fun h => by
      obtain ⟨i', n, rc, g1, g2, -⟩ := own_pos h; cases g1; exact (List.getElem?_eq_some_iff.1 g2).1.le
    have := same_pos hc hw h1 h2 (il e2h) (il e1h) (past_of e2h) (past_of e1h) ha2 ha1 h.symm
    refine bar_cross (b := wgb t) e1h e2h hc (by rw [wgb_eq hw h1 h2]; exact wgb_in h2) (wgb_in h1) (by rw [wgb_ls]; exact hn) ?_ c1 c2
    rw [wgb_ls]; omega
end Lachesis.MegaMoe.Epi
#print axioms Lachesis.MegaMoe.Epi.later_in
