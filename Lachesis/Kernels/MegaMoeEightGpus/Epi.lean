import Kernels.MegaMoeEightGpus.EpiA
import Kernels.MegaMoeEightGpus.Parts
import Kernels.MegaMoeEightGpus.PartsJob
import Kernels.MegaMoeEightGpus.TotalDef
import Kernels.MegaMoeEightGpus.BarX
import Kernels.MegaMoeEightGpus.SlotR
import Kernels.MegaMoeEightGpus.ToldB

/-! # Where in its task a lane of the epilogue is

The barriers of the epilogue's halves, 3 and 4, and that of all its warps, 2, are two clocks. A task ends at barrier 2; the lines in it have their number of passed barriers of the half. -/

namespace Lachesis.MegaMoeEightGpus.Epi
open Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World Exec.Ring

set_option maxRecDepth 100000

def segOk (q : Nat) : Bool := match tab segT q with
  | none => true
  | some a => (match cutOf q with | some _ => predT q | none => [q - 1]).all fun p => (opens p && decide (a = 0)) || (!opens p && !inB (barLs 2) p && match tab segT p with | some b => decide (a = b + if inB wgLs p then 1 else 0) | none => false)
theorem seg_ok : ((List.range 2339).all fun j => segOk (3428 + j)) = true := by decide +kernel
theorem seg_dom : segT.all (fun (a, b, x) => Nat.ble 3428 a && Nat.ble b 5767 && decide (0 ≤ x)) = true := by decide
theorem seg_in {q : Nat} {a : Int} (h : tab segT q = some a) : 3428 ≤ q ∧ q < 5767 ∧ 0 ≤ a := by
  have key : ∀ l : List (Nat × Nat × Int), l.all (fun (a, b, x) => Nat.ble 3428 a && Nat.ble b 5767 && decide (0 ≤ x)) = true → tab l q = some a → 3428 ≤ q ∧ q < 5767 ∧ 0 ≤ a := by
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
theorem seg_len {q : Nat} {a : Int} (h : tab segT q = some a) : q < tlen := by have := seg_in h; unfold tlen; omega

theorem cntL_step {L : List Nat} {st : Nat → State} {i : Nat} : cntL L st (i + 1) = cntL L st i + if (st i).pc ∈ L then 1 else 0 := rfl
theorem cntL_zero {L : List Nat} {st : Nat → State} : ∀ {i}, (∀ m < i, (st m).pc ∉ L) → cntL L st i = 0
  | 0, _ => rfl
  | i + 1, h => by rw [cntL_step, cntL_zero fun m hm => h m (by omega), ite_eq_right (h i (by omega))]
/-- A line at the count of a later visit to the list. -/
theorem cntL_le {L : List Nat} {st : Nat → State} {i j : Nat} (hi : (st i).pc ∈ L) (h : cntL L st j ≤ cntL L st i) : j ≤ i := by
  by_contra hc
  have := cntL_mono (L := L) (st := st) (show i + 1 ≤ j by omega)
  rw [cntL_step, ite_eq_left hi] at this; omega

variable {k : Job} {C : Calls} {W : World k C}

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

theorem bar_mask : ∀ b : Fin 16, ∀ p ∈ barLs b, (line p).2.mask.isSome := by decide +kernel
/-- A thread that has passed a barrier's line has waited there. -/
theorem bar_past {t : Thread k} {i n : Nat} {b : Fin 16} (hi : i ≤ (W.runs t).length) (hp : W.Past t i) (h1 : wp t ∈ barW b) (hc : n < cntL (barLs b) (W.st t) i) : ∃ i' < i, ∃ (u v : Val) (a q' : W.E), W.pc t i' ∈ barLs b ∧ cntL (barLs b) (W.st t) i' = n ∧ W.H.ev a = .own t (t, i') 2 (bArr k t.1 b u) ∧ W.H.ev q' = .own t (t, i') 3 (bWait k t.1 b u.phase v) ∧ (barP W).wait ⟨t.1, b⟩ (n + 1) q' := by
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
  have hf := W.all_good hr' (bar_mask b _ h3) hd (hp.mono h2.le)
  have hv : Valid (env k t) (W.st t i') (W.runs t)[i'] (W.st t (i' + 1)) := by
    have N := W.nx hr'
    rcases N.next with hv | hf'
    · exact hv
    · exfalso; rw [(N.fails rfl hf').1] at hf; cases hf
  obtain ⟨u, v, g2, g3, -⟩ := bar_at hi' (hp.mono h2.le) h3 h1 hv hf
  obtain ⟨a, ha⟩ := hd ((own_of hr').2 (by rw [g2]; rfl) : ownAt W.X.all t i' 2 0 = some (bArr k t.1 b u))
  obtain ⟨q', hq'⟩ := hd ((own_of hr').2 (by rw [g3]; rfl) : ownAt W.X.all t i' 3 0 = some (bWait k t.1 b u.phase v))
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
  | zero => intro a _ h; have := seg_in h; have h3 := (W.way t).pc0; have := (W.way t).code.cases; change W.pc t 0 = _ at h3; omega
  | succ i ih =>
    intro a hi h
    have hc := (W.way t).came (by omega) (seg_len h) (by have := seg_in h; change W.pc t (i + 1) ≠ 0; omega)
    have h1 := List.all_eq_true.1 seg_ok (W.pc t (i + 1) - 3428) (List.mem_range.2 (by have := seg_in h; omega))
    rw [show 3428 + (W.pc t (i + 1) - 3428) = W.pc t (i + 1) by have := seg_in h; omega] at h1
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

/-- Every line of `R` but the first is come to only from lines of `R`. -/
def closedR (R : List (Nat × Nat)) : Bool := R.all fun (a, b) => Nat.ble b tlen && (List.range (b - a)).all fun j => Nat.beq (a + j) 0 || (match cutOf (a + j) with | some _ => predT (a + j) | none => [a + j - 1]).all (within R)
/-- A thread that stands at one of such lines has been at no others, but for the two before the text. -/
theorem closed_all {R : List (Nat × Nat)} (ok : closedR R = true) {t : Thread k} :
    ∀ {i : Nat}, i ≤ (W.runs t).length → within R (W.pc t i) = true → ∀ m ≤ i, within R (W.pc t m) = true ∨ 6503 ≤ W.pc t m := by
  intro i
  induction i with
  | zero => intro _ h m hm; obtain rfl : m = 0 := by omega
            exact .inl h
  | succ i ih =>
    intro hi h m hm
    rcases Nat.lt_or_eq_of_le hm with hm | rfl
    swap
    · exact .inl h
    obtain ⟨⟨a, b⟩, h1, h2⟩ := List.any_eq_true.1 h
    simp only [Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq] at h2
    have h0 := List.all_eq_true.1 ok _ h1
    simp only [Bool.and_eq_true, ble_dec, decide_eq_true_eq] at h0
    have hl : W.pc t (i + 1) < tlen := by omega
    have h3 := List.all_eq_true.1 h0.2 (W.pc t (i + 1) - a) (List.mem_range.2 (by omega))
    rw [show a + (W.pc t (i + 1) - a) = W.pc t (i + 1) by omega, Bool.or_eq_true, beq_dec, decide_eq_true_eq] at h3
    have T := W.way t
    by_cases h4 : W.pc t (i + 1) = 0
    · right
      have h5 := T.skip_le hi hl
      have h6 : i + 1 ≤ skip (env k t) := by
        by_contra hc
        have h7 := T.lt_text (i := i) (by omega) (by omega)
        rcases T.goes (i := i) (by omega) with h8 | ⟨h8, -⟩
        · have := T.code.cases; change W.pc t (i + 1) = _ at h8; omega
        · have h8 := predT_ok h7 h8 (by change (cutOf (W.pc t (i + 1))).isSome; rw [h4]; decide)
          change _ ∈ predT (W.pc t (i + 1)) at h8
          rw [h4, show predT 0 = [] by decide +kernel] at h8; cases h8
      have := (T.before (i := m) (by omega) (by omega)).1
      change W.pc t m = _ at this; omega
    · exact ih (by omega) (List.all_eq_true.1 (h3.resolve_left h4) _ (T.came (by omega) hl h4).2) m (by omega)

/-- The lines before the first task. -/
def early : List (Nat × Nat) := [(0, 286), (1088, 1095), (1102, 1107), (3249, 3256), (3257, 3428)]
theorem early_ok : closedR early = true := by decide +kernel
theorem early_bars : (barLs 2 ++ wgLs).all (fun p => !within early p && Nat.blt p 6503) = true := by decide

/-- **Two threads of a half start a task with as many of its barriers passed.** -/
theorem starts_le {t u : Thread k} {s s' : Nat} (hc : u.1.val = t.1.val) (hw : (wp t - 8) / 4 = (wp u - 8) / 4) (h1 : 8 ≤ wp t ∧ wp t < 16) (h2 : 8 ≤ wp u ∧ wp u < 16) (hs : s < (W.runs t).length) (hs' : s' < (W.runs u).length) (hp : W.Past t (s + 1)) (hp' : W.Past u (s' + 1))
    (hg : opens (W.pc t s) = true) (h : cntL (barLs 2) (W.st t) (s + 1) = cntL (barLs 2) (W.st u) (s' + 1)) : cntL wgLs (W.st t) (s + 1) ≤ cntL wgLs (W.st u) (s' + 1) := by
  have hcase : W.pc t s = 3427 ∨ W.pc t s ∈ barLs 2 := by
    simp only [opens, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true, Nat.beq_eq] at hg
    change _ ∨ W.pc t s ∈ [5160, 5765, 5777, 5787]; simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
  rcases hcase with hg | hg
  · have he := closed_all (W := W) (t := t) (i := s) early_ok hs.le (by rw [hg]; decide)
    rw [cntL_zero (L := wgLs) fun m hm hx => ?_]
    · exact Nat.zero_le _
    · have := List.all_eq_true.1 early_bars _ (List.mem_append_right (barLs 2) hx)
      rw [Bool.and_eq_true, Bool.not_eq_true', blt_dec, decide_eq_true_eq] at this
      rcases he m (by omega) with h | h
      · rw [show within early (W.st t m).pc = true from h] at this; exact Bool.false_ne_true this.1.symm
      · change (W.st t m).pc ≥ 6503 at h; omega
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
end Lachesis.MegaMoeEightGpus.Epi
