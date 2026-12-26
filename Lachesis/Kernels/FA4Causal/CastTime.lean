import Kernels.FA4Causal.Cast
import Kernels.FA4Causal.CellsProt

/-! # The uses of a cell of Tensor Memory in time -/

namespace Lachesis.FA4Causal
open Front Flow Exec Exec.Ring

variable {k : KLaunch} {d : KDecoded} {q : Call} {pre runs : Thread k → List Rec} {E : Type} {H : Exec (ids (Thread k) Nat Nat Loc) E}

/-- When a unit's access is issued. -/
def Tim_ (k : KLaunch) (q : Call) (runs P : Thread k → List Rec) (ts : Thread k → List (Option Item)) (F' : Thread k → List Item) (H : Exec (ids (Thread k) Nat Nat Loc) E) (c : Nat) (e : E) (T : Nat) : Prop :=
  ∃ (t : Thread k) (x : Item) (i : Nat) (op : AsyncOp) (i0 : E) (b1 : Access Loc E .unit), Do k q runs P ts F' H t x i 0 (.issue op) i0 ∧ H.ev e = .unit i0 b1 ∧ t.1.val = c ∧ T = tau k q c (world runs c) (wp t) x.place

theorem tau_work {c : Nat} {W : World} {w t j s : Nat} (hw : w ≤ 12) (ht : t < W.T) : tau k q c W w (t + 1, j, s) = 1000 * (W.K k q c t + t + j + 10) + slotOf w s := by
  unfold tau
  simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
  rw [ite_eq_right (by omega), ite_eq_right (by omega), Nat.add_zero]
theorem tau_12 {c : Nat} {W : World} {w t j s : Nat} (hw : w = 12) (ht : t < W.T) : tau k q c W w (t + 1, j, s) = 1000 * (W.K k q c t + t + j + 10) + (100 + s) := by
  rw [tau_work (by omega) ht]; unfold slotOf; rw [ite_eq_right (by omega), ite_eq_left hw]
theorem tau_8 {c : Nat} {W : World} {w t j s : Nat} (hw : w < 8) (ht : t < W.T) : tau k q c W w (t + 1, j, s) = 1000 * (W.K k q c t + t + j + 10) + (if s ≤ 8 then 200 + s else 500 + s) := by
  rw [tau_work (by omega) ht]; unfold slotOf; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left hw]
theorem tau_11 {c : Nat} {W : World} {w t j s : Nat} (hw : 8 ≤ w ∧ w < 12) (ht : t < W.T) : tau k q c W w (t + 1, j, s) = 1000 * (W.K k q c t + t + j + 10) + (300 + s) := by
  rw [tau_work (by omega) ht]; unfold slotOf; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left hw.2]
theorem K_all (W : World) (c t t' : Nat) : (t < t' → W.K k q c t + W.n k q c t ≤ W.K k q c t') ∧ (t' < t → W.K k q c t' + W.n k q c t' ≤ W.K k q c t) ∧ (t = t' → W.K k q c t = W.K k q c t' ∧ W.n k q c t = W.n k q c t') :=
  ⟨K_le, K_le, fun h => by subst h; exact ⟨rfl, rfl⟩⟩

namespace Play
variable {P Q : Thread k → List Rec} {ts : Thread k → List (Option Item)} {F' : Thread k → List Item} {z : Thread k → State}
  (W : Play k d q pre runs H P Q ts F' z) {t u v : Thread k} {i i' j j' m n p c g h r s t1 : Nat} {x x' xa : Item} {rc : Rec} {e e' i0 i1 a b f : E} {y y' : Ev Loc} {en en' : Entry} {op op' : AsyncOp} {b1 b2 : Access Loc E .unit} {A B : Nat}
include W

set_option quotPrecheck false in
local notation "Doo" => Do k q runs P ts F' H
set_option quotPrecheck false in
local notation "Celt" => Cel k q runs P ts F' H
set_option quotPrecheck false in
local notation "Tim" => Tim_ k q runs P ts F' H c

theorem tim_is (D : Doo t x i 0 (.issue op) i0) (he : H.ev e = .unit i0 b1) (hc : t.1.val = c) (h : Tim e A) : A = tau k q c (world runs c) (wp t) x.place := by
  obtain ⟨t', x', i', op', i0', b1', D', he', hc', rfl⟩ := h
  rw [he] at he'; cases he'
  have h1 := D.ev.symm.trans D'.ev
  simp only [Event.own.injEq, Prod.mk.injEq] at h1
  obtain ⟨rfl, ⟨-, rfl⟩, -⟩ := h1
  obtain ⟨⟨_, s1⟩, -⟩ := D; obtain ⟨⟨_, s2⟩, -⟩ := D'
  rcases x.toEntry.tri x'.toEntry with h | h | h
  · exact absurd ((W.lt_iff s1.came s2.came).2 h) (Nat.lt_irrefl _)
  · rw [h]
  · exact absurd ((W.lt_iff s2.came s1.came).2 h) (Nat.lt_irrefl _)

/-- Two works of one thread, one of them writing, in the pipe. -/
theorem in_pipe' (D : Doo t x i 0 (.issue op) i0) (D' : Doo t x' i' 0 (.issue op') i1) (he : H.ev a = .unit i0 b1) (he' : H.ev b = .unit i1 b2) (hc : t.1.val = c) (hc' : t.1.val = c) (hA : Tim a A) (hB : Tim b B) (h1 : pipes (op, b1.op.operand?) (op', b2.op.operand?) = true) (h2 : pipes (op', b2.op.operand?) (op, b1.op.operand?) = true)
    (hn : op ≠ .tcCp true) (hn' : op' ≠ .tcCp true) (hu : ¬H.SameUnit a b) : A < B ∧ H.BaseCause a b ∨ B < A ∧ H.BaseCause b a := by
  obtain rfl := W.tim_is D he hc hA
  obtain rfl := W.tim_is D' he' hc' hB
  subst hc
  have m1 := W.ent D.seen.choose_spec.came
  have m2 := W.ent D'.seen.choose_spec.came
  rcases x.toEntry.tri x'.toEntry with h | h | h
  · exact .inl ⟨tau_lt (W.wp_lt t) m1 m2 h, (W.piped D D' h he he' h1 hn).reach⟩
  · obtain rfl := W.issue_one D D' h ⟨_, he⟩
    exact (hu ⟨i0, by simp [issueOf, he], by simp [issueOf, he']⟩).elim
  · exact .inr ⟨tau_lt (W.wp_lt t) m2 m1 h, (W.piped D' D h he' he h2 hn').reach⟩

set_option hygiene false in
/-- Times compared. -/
macro "tmo" : tactic => `(tactic| (
  have ea := W.tim_is D he hc hA
  have eb := W.tim_is D' he' hc' hB
  have g := K_all (k := k) (q := q) (world runs c) c t1 t2
  first | rw [place_of hx, tau_12 hl.1 ht] at ea | rw [place_of hx, tau_8 hw1 ht] at ea | rw [place_of hx, tau_11 hw1 ht] at ea
  first | rw [place_of hx', tau_12 hl'.1 ht'] at eb | rw [place_of hx', tau_8 hw' ht'] at eb | rw [place_of hx', tau_11 hw' ht'] at eb
  clear hA hB h8 h9
  try unfold sAt at ea
  try unfold sAt at eb
  try unfold mAt at ea
  try unfold mAt at eb
  split_ifs at ea eb <;> omega))

variable (hP : ∀ t, P t = runs t)
include hP

/-- **Two works on a cell, the first writing, are in the order of their times.** -/
theorem time_order (ha : Celt c r p a) (hb : Celt c r p b) (hua : IsUnit H a) (hub : IsUnit H b) (hw : H.Writes a) (hu : ¬H.SameUnit a b) {A B : Nat} (hA : Tim a A) (hB : Tim b B) : A < B ∧ H.BaseCause a b ∨ B < A ∧ H.BaseCause b a := by
  obtain ⟨i8, b8, h8⟩ := hua
  obtain ⟨i9, b9, h9⟩ := hub
  have wr {i0 : E} {b1 : Access Loc E .unit} (he : H.ev a = .unit i0 b1) : b1.op.writes = true := by simpa [Exec.Writes, acc?, he] using hw
  cases ha with
  | grant D => rw [D.ev] at h8; cases h8
  | free D => rw [D.ev] at h8; cases h8
  | @prob _ _ _ _ _ _ _ _ _ _ _ _ D he hc hl hx ht h1 hj hu hn hb => have := wr he; rw [hb] at this; cases this
  | ld D he => have := wr he; cases this
  | out D he => have := wr he; cases this
  | @score t x i i0 b1 t1 j h n _ D he hc hl hx ht hj hh hn hb1 hf hp =>
    have hop : b1.op.operand? = none := by rcases hb1 with ⟨_, e⟩ | ⟨-, _, e⟩ <;> [(rw [e]; rfl); (have := wr he; rw [e] at this; cases this)]
    cases hb with
    | grant D' => rw [D'.ev] at h9; cases h9
    | free D' => rw [D'.ev] at h9; cases h9
    | @score t' x' i' i1 b2 t2 j2 h' n' _ D' he' hc' hl' hx' ht' hj' hh' hn' hb2 hf' hp' =>
      obtain rfl := W.lead_one hl hl' hc hc'
      obtain rfl : h' = h := by omega
      have h2 := hb2.oper
      exact W.in_pipe' D D' he he' hc hc' hA hB (by rcases h2 with h | h <;> rw [hop, h] <;> simp [pipes]) (by rcases h2 with h | h <;> rw [hop, h] <;> simp [pipes]) nofun nofun hu
    | @prob t' x' i' i1 b2 t2 j2 h' n' _ _ _ D' he' hc' hl' hx' ht' h1' hj' hh' hn' hb2 hf' hp' =>
      obtain rfl := W.lead_one hl hl' hc hc'
      obtain rfl : h' = h := by omega
      rcases Nat.lt_or_ge ((World.K k q c (world runs c)) t1 + j) ((World.K k q c (world runs c)) t2 + j2) with hlt | hge
      · exact .inl ⟨by tmo, ((W.score_prob hl hc D rfl he hb1.obj hh hj hn (place_of hx) D' rfl ht' h1' hj' (place_of hx') hlt).path (work_edge he' (by rw [hb2]; rfl)))⟩
      · refine .inr ⟨by tmo, (W.piped D' D (lt_place (place_of hx') (place_of hx) ?_) he' he (by rw [hop, hb2]; rfl) nofun).reach⟩
        rcases K_le2 hge hj with h | ⟨rfl, h⟩
        · omega
        · refine .inr ⟨rfl, ?_⟩
          rcases Nat.lt_or_eq_of_le h with h | rfl
          · exact .inl h
          · refine .inr ⟨rfl, ?_⟩
            unfold mAt sAt; rw [ite_eq_left hj]; first | (rw [ite_eq_right (show ¬j = 0 by omega)]; plc) | (rw [ite_eq_right (show ¬j2 = 0 by omega)]; plc)
    | sum D' he' hc' hl' hx' ht' h1' hj' hh' hn' hb2 hf' hp' => omega
    | @ld t' x' i' i1 t2 j2 n' _ _ D' he' hc' hw' hx' ht' hj' hn' hr' hp' =>
      obtain rfl : h = wp t' / 4 := by omega
      rcases Nat.lt_or_ge ((World.K k q c (world runs c)) t2 + j2) ((World.K k q c (world runs c)) t1 + j) with hlt | hge
      · exact .inr ⟨by tmo, ((W.lane_score (w := false) hP D' he' rfl hc' hw' rfl ht' hj' (place_of hx') (by omega) hl hc D rfl ht hj (place_of hx) hlt).path (work_edge he hb1.obj))⟩
      · refine .inl ⟨by tmo, ((W.to_lane hl D rfl he hb1.obj hc hc' hw' ht' hj' D' rfl (place_of hx') (by omega) hge fun w l pl ha => ?_).path (work_edge he' rfl))⟩
        have := place_of hx; simp only [Entry.place, Prod.mk.injEq] at this
        obtain ⟨e1, e2, e3⟩ := this
        rw [e1, e2, e3]; exact score_due hj hn hh ha
    | @st t' x' i' i1 t2 j2 n' _ _ D' he' hc' hw' hx' ht' hj' hn' hr' hp' =>
      obtain rfl : h = wp t' / 4 := by omega
      rcases Nat.lt_or_ge ((World.K k q c (world runs c)) t2 + j2) ((World.K k q c (world runs c)) t1 + j) with hlt | hge
      · exact .inr ⟨by tmo, ((W.lane_score (w := true) hP D' he' rfl hc' hw' rfl ht' hj' (place_of hx') (by plc) hl hc D rfl ht hj (place_of hx) hlt).path (work_edge he hb1.obj))⟩
      · refine .inl ⟨by tmo, ((W.to_lane hl D rfl he hb1.obj hc hc' hw' ht' hj' D' rfl (place_of hx') (by plc) hge fun w l pl ha => ?_).path (work_edge he' rfl))⟩
        have := place_of hx; simp only [Entry.place, Prod.mk.injEq] at this
        obtain ⟨e1, e2, e3⟩ := this
        rw [e1, e2, e3]; exact score_due hj hn hh ha
    | again D' he' hc' hw' hx' ht' h1' hj' hh' hn' hs' hb2 hf' hr' hp' => omega
    | out D' he' hc' hw' hx' ht' hh' hn' hr' hp' => omega
  | @st t x i i0 t1 j n _ _ D he hc hw1 hx ht hj hn hr hp =>
    cases hb with
    | grant D' => rw [D'.ev] at h9; cases h9
    | free D' => rw [D'.ev] at h9; cases h9
    | @score t' x' i' i1 b2 t2 j2 h' n' _ D' he' hc' hl' hx' ht' hj' hh' hn' hb2 hf' hp' =>
      obtain rfl : h' = wp t / 4 := by omega
      rcases Nat.lt_or_ge ((World.K k q c (world runs c)) t1 + j) ((World.K k q c (world runs c)) t2 + j2) with hlt | hge
      · exact .inl ⟨by tmo, ((W.lane_score (w := true) hP D he rfl hc hw1 rfl ht hj (place_of hx) (by plc) hl' hc' D' rfl ht' hj' (place_of hx') hlt).path (work_edge he' hb2.obj))⟩
      · refine .inr ⟨by tmo, ((W.to_lane hl' D' rfl he' hb2.obj hc' hc hw1 ht hj D rfl (place_of hx) (by plc) hge fun w l pl ha => ?_).path (work_edge he rfl))⟩
        have := place_of hx'; simp only [Entry.place, Prod.mk.injEq] at this
        obtain ⟨e1, e2, e3⟩ := this
        rw [e1, e2, e3]; exact score_due hj' hn' hh' ha
    | @prob t' x' i' i1 b2 t2 j2 h' n' _ _ _ D' he' hc' hl' hx' ht' h1' hj' hh' hn' hb2 hf' hp' =>
      obtain rfl : h' = wp t / 4 := by omega
      rcases Nat.lt_or_ge ((World.K k q c (world runs c)) t1 + j) ((World.K k q c (world runs c)) t2 + j2) with hlt | hge
      · exact .inl ⟨by tmo, ((W.store_prob hP D he rfl hc hw1 rfl ht hj (place_of hx) hn hl' hc' D' rfl ht' h1' hj' (place_of hx') (by omega) hlt).path (work_edge he' (by rw [hb2]; rfl)))⟩
      · refine .inr ⟨by tmo, ((W.to_lane hl' D' rfl he' (by rw [hb2]; rfl) hc' hc hw1 ht hj D rfl (place_of hx) (by plc) hge fun w l pl ha => ?_).path (work_edge he rfl))⟩
        have := place_of hx'; simp only [Entry.place, Prod.mk.injEq] at this
        obtain ⟨e1, e2, e3⟩ := this
        rw [e1, e2, e3]; exact sum_due h1' (by plc) hh' le_rfl ha
    | sum D' he' hc' hl' hx' ht' h1' hj' hh' hn' hb2 hf' hp' => omega
    | ld D' he' hc' hw' hx' ht' hj' hn' hr' hp' =>
      obtain rfl := W.lane_ext hc hc' hr hr' (by omega)
      exact W.in_pipe' D D' he he' hc hc' hA hB rfl rfl nofun nofun hu
    | st D' he' hc' hw' hx' ht' hj' hn' hr' hp' =>
      obtain rfl := W.lane_ext hc hc' hr hr' (by omega)
      exact W.in_pipe' D D' he he' hc hc' hA hB rfl rfl nofun nofun hu
    | again D' he' hc' hw' hx' ht' h1' hj' hh' hn' hs' hb2 hf' hr' hp' => omega
    | out D' he' hc' hw' hx' ht' hh' hn' hr' hp' => omega
  | @sum t x i i0 b1 t1 j h n _ D he hc hl hx ht h1 hj hh hn hb1 hf hp =>
    have hop : b1.op.operand? = none := by rcases hb1 with ⟨_, e⟩ | ⟨-, _, e⟩ <;> [(rw [e]; rfl); (have := wr he; rw [e] at this; cases this)]
    cases hb with
    | grant D' => rw [D'.ev] at h9; cases h9
    | free D' => rw [D'.ev] at h9; cases h9
    | score D' he' hc' hl' hx' ht' hj' hh' hn' hb2 hf' hp' => omega
    | prob D' he' hc' hl' hx' ht' h1' hj' hh' hn' hb2 hf' hp' => omega
    | @sum t' x' i' i1 b2 t2 j2 h' n' _ D' he' hc' hl' hx' ht' h1' hj' hh' hn' hb2 hf' hp' =>
      obtain rfl := W.lead_one hl hl' hc hc'
      obtain rfl : h' = h := by omega
      have h2 := hb2.oper
      exact W.in_pipe' D D' he he' hc hc' hA hB (by rcases h2 with h | h <;> rw [hop, h] <;> simp [pipes]) (by rcases h2 with h | h <;> rw [hop, h] <;> simp [pipes]) nofun nofun hu
    | ld D' he' hc' hw' hx' ht' hj' hn' hr' hp' => omega
    | st D' he' hc' hw' hx' ht' hj' hn' hr' hp' => omega
    | @again t' x' i' i1 t2 j2 h' n' _ p2 p3 w b2 D' he' hc' hw' hx' ht' h1' hj' hh' hn' hs' hb2 hf' hr' hp' =>
      obtain rfl : h' = h := by omega
      have ho2 : b2.op.obj = false := by cases w <;> obtain ⟨_, e⟩ := hb2 <;> rw [e] <;> rfl
      have hop2 : (if w then AsyncOp.tcSt else AsyncOp.tcLd).tcgen05 = true := by cases w <;> rfl
      rcases Nat.lt_or_ge ((World.K k q c (world runs c)) t2 + j2) ((World.K k q c (world runs c)) t1 + j) with hlt | hge
      · refine .inr ⟨by tmo, ((W.lane_sum (w := w) D' he' ho2 hc' hw' hh h1' hj'.le (place_of hx') (a1 := if w then 50 * h' + 25 else 50 * h' + 26) (s2 := if w then p2 else p3) (a2 := 50 * h' + 27) ?_ ?_ ?_ hl hc D rfl ht h1 hj (place_of hx) hlt).path (work_edge he hb1.obj))⟩
        · subst hc'; cases w <;> [exact hs'.2.2; exact hs'.2.1]
        · subst hc'; exact again_in hw' ht' h1' hj' hh
        · rw [ite_eq_left hj']; cases w <;> simp <;> omega
      · exact .inl ⟨by tmo, ((W.sum_again hl hc D rfl he hb1.obj hh h1 (by plc) (place_of hx) hc' hw' D' hop2 ht' h1' hj' (n := 2 * n' + if w then 1 else 0) (by rw [place_of hx', Nat.add_assoc]) (by subst hc'; exact hs'.1) hge).path (work_edge he' ho2))⟩
    | @out t' x' i' i1 t2 h' n' _ _ D' he' hc' hw' hx' ht' hh' hn' hr' hp' =>
      obtain rfl : h' = h := by omega
      rcases Nat.lt_or_ge t2 t1 with hlt | hge
      · have h7 : B < A := by tmo
        subst hc'
        obtain ⟨p1, -, s1, s2⟩ := out_in (k := k) (q := q) (c := t'.1) (Wo := world runs t'.1) (l := ln t') hw' ht' hh
        have := K_le (k := k) (q := q) (c := t'.1) (W := world runs t'.1) hlt
        exact .inr ⟨h7, ((W.lane_sum (w := false) D' he' rfl rfl hw' hh (n_pos t2) le_rfl (place_of hx') s1 s2 (by rw [ite_eq_right (by omega)]; omega) hl hc D rfl ht h1 hj (place_of hx) (by omega)).path (work_edge he hb1.obj))⟩
      · exact .inl ⟨by tmo, ((W.sum_out hl hc D rfl he hb1.obj hh hj (by plc) (place_of hx) hc' hw' D' rfl ht' (place_of hx') hge).path (work_edge he' rfl))⟩
  | @again t x i i0 t1 j h n _ p2 p3 w b1 D he hc hw1 hx ht h1 hj hh hn hs hb1 hf hr hp =>
    obtain rfl : w = true := by cases w <;> [(obtain ⟨_, e⟩ := hb1; have := wr he; rw [e] at this; cases this); rfl]
    obtain ⟨v1, hv1⟩ := hb1
    have hop : b1.op.operand? = none := by rw [hv1]; rfl
    have ho1 : b1.op.obj = false := by rw [hv1]; rfl
    cases hb with
    | grant D' => rw [D'.ev] at h9; cases h9
    | free D' => rw [D'.ev] at h9; cases h9
    | score D' he' hc' hl' hx' ht' hj' hh' hn' hb2 hf' hp' => omega
    | prob D' he' hc' hl' hx' ht' h1' hj' hh' hn' hb2 hf' hp' => omega
    | ld D' he' hc' hw' hx' ht' hj' hn' hr' hp' => omega
    | st D' he' hc' hw' hx' ht' hj' hn' hr' hp' => omega
    | @sum t' x' i' i1 b2 t2 j2 h' n' _ D' he' hc' hl' hx' ht' h1' hj' hh' hn' hb2 hf' hp' =>
      obtain rfl : h' = h := by omega
      rcases Nat.lt_or_ge ((World.K k q c (world runs c)) t1 + j) ((World.K k q c (world runs c)) t2 + j2) with hlt | hge
      · have hs21 : (⟨t1 + 1, j, 50 * h' + 25, .tcwait p2 true⟩ : Entry) ∈ prog k q t.1 (wld runs t) (wp t) (ln t) := by subst hc; exact hs.2.1
        refine .inl ⟨by tmo, ((W.lane_sum (w := true) D he ho1 hc hw1 hh h1 hj.le (place_of hx) (a1 := 50 * h' + 25) (a2 := 50 * h' + 27) hs21 ?_ ?_ hl' hc' D' rfl ht' h1' hj' (place_of hx') hlt).path (work_edge he' hb2.obj))⟩
        · subst hc; exact again_in hw1 ht h1 hj hh
        · rw [ite_eq_left hj]; simp; omega
      · exact .inr ⟨by tmo, ((W.sum_again hl' hc' D' rfl he' hb2.obj hh h1' (by plc) (place_of hx') hc hw1 D rfl ht h1 hj (n := 2 * n + 1) (by rw [place_of hx]; simp [Nat.add_assoc]) (by subst hc; exact hs.1) hge).path (work_edge he ho1))⟩
    | @again t' x' i' i1 t2 j2 h' n' _ _ _ w b2 D' he' hc' hw' hx' ht' h1' hj' hh' hn' hs' hb2 hf' hr' hp' =>
      obtain rfl := W.lane_ext hc hc' hr hr' (by omega)
      refine W.in_pipe' D D' he he' hc hc' hA hB ?_ ?_ nofun (by cases w <;> nofun) hu <;> cases w <;> obtain ⟨_, e⟩ := hb2 <;> rw [hop, e] <;> rfl
    | out D' he' hc' hw' hx' ht' hh' hn' hr' hp' =>
      obtain rfl := W.lane_ext hc hc' hr hr' (by omega)
      exact W.in_pipe' D D' he he' hc hc' hA hB (by rw [hop]; rfl) (by rw [hop]; rfl) nofun nofun hu


end Play
end Lachesis.FA4Causal
