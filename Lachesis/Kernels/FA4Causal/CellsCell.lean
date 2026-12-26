import Kernels.FA4Causal.CellsGate

/-! # The uses of one cell are in order -/

namespace Lachesis.FA4Causal
open Front Flow Exec Exec.Ring

variable {k : KLaunch} {d : KDecoded} {q : Call} {pre runs : Thread k → List Rec} {E : Type} {H : Exec (ids (Thread k) Nat Nat Loc) E}

theorem Entry.tri (x y : Entry) : x.lt y ∨ x.place = y.place ∨ y.lt x := by
  unfold Entry.lt; simp only [Entry.place, Prod.mk.injEq]; omega

/-- An access by a unit. -/
def IsUnit (H : Exec (ids (Thread k) Nat Nat Loc) E) (e : E) : Prop := ∃ i0 b, H.ev e = .unit i0 b

namespace Play
variable {P Q : Thread k → List Rec} {ts : Thread k → List (Option Item)} {F' : Thread k → List Item} {z : Thread k → State}
  (W : Play k d q pre runs H P Q ts F' z) {t u v : Thread k} {i i' j j' m n p c g h r s t1 : Nat} {x x' xa : Item} {rc : Rec} {e e' i0 i1 a b f : E} {y y' : Ev Loc} {en en' : Entry} {op op' : AsyncOp} {b1 b2 : Access Loc E .unit}
include W

set_option quotPrecheck false in
local notation "Doo" => Do k q runs P ts F' H
set_option quotPrecheck false in
local notation "Celt" => Cel k q runs P ts F' H

/-- What issues work is one event of its entry. -/
theorem issue_one (D : Doo t x i 0 (.issue op) i0) (D' : Doo t x' i' 0 (.issue op') i1) (hp : x.place = x'.place) (hu : ∃ b1, H.ev a = .unit i0 b1) : i0 = i1 := by
  obtain ⟨⟨rc, hs⟩, e1⟩ := D; obtain ⟨⟨rc', hs'⟩, e2⟩ := D'
  obtain ⟨rfl, rfl⟩ := W.one hs.came hs'.came hp
  have := hs.rec_.symm.trans hs'.rec_; cases this
  obtain ⟨b1, ha⟩ := hu
  obtain ⟨t', i', n, j, r2, y', b0, h0', hr', -, hb, -⟩ := W.V.of_unit ha
  rw [e1] at h0'; cases h0'
  rw [hs.rec_] at hr'; cases hr'
  have hne : rc.unit ≠ [] := fun h => by rw [h] at hb; cases hb
  obtain ⟨_, _, heq, hr1, j1, hj1⟩ := W.V.of_own e1
  cases heq
  rw [hs.rec_] at hr1; cases hr1
  obtain ⟨op1, h1, -⟩ := hs.is.issue hne hj1
  rw [h1] at hj1
  rcases j1 with _ | j1 <;> simp at hj1
  subst hj1
  exact (W.V.once e1 e2 hs.rec_ h1).1

/-- Two works of one thread, one of them writing, in the pipe. -/
theorem in_pipe (D : Doo t x i 0 (.issue op) i0) (D' : Doo t x' i' 0 (.issue op') i1) (he : H.ev a = .unit i0 b1) (he' : H.ev b = .unit i1 b2) (h1 : pipes (op, b1.op.operand?) (op', b2.op.operand?) = true) (h2 : pipes (op', b2.op.operand?) (op, b1.op.operand?) = true)
    (hn : op ≠ .tcCp true) (hn' : op' ≠ .tcCp true) (hu : ¬H.SameUnit a b) : H.BaseCause a b ∨ H.BaseCause b a := by
  rcases x.toEntry.tri x'.toEntry with h | h | h
  · exact .inl (W.piped D D' h he he' h1 hn).reach
  · obtain rfl := W.issue_one D D' h ⟨_, he⟩
    exact (hu ⟨i0, by simp [issueOf, he], by simp [issueOf, he']⟩).elim
  · exact .inr (W.piped D' D h he' he h2 hn').reach

omit W in
theorem place_of {x : Item} {a b s : Nat} {ac : Act} (h : x.toEntry = ⟨a, b, s, ac⟩) : x.place = (a, b, s) := congrArg Entry.place h
omit W in
theorem _root_.Lachesis.FA4Causal.AddsTo.oper {ac : Bool} {o : Op E .unit} (h : AddsTo ac o) : o.operand? = none ∨ o.operand? = some .acc := by rcases h with ⟨_, rfl⟩ | ⟨-, _, rfl⟩ <;> [exact .inl rfl; exact .inr rfl]

/-- A lane is told by its row. -/
theorem lane_ext (hc : t.1.val = c) (hc' : u.1.val = c) (hr : r = 32 * (wp t % 4) + ln t) (hr' : r = 32 * (wp u % 4) + ln u) (h4 : wp t / 4 = wp u / 4) : u = t := by
  have h1 : ln t < 32 := Nat.mod_lt _ (by decide)
  have h2 : ln u < 32 := Nat.mod_lt _ (by decide)
  exact thr_ext (hc'.trans hc.symm) (by omega) (by omega)
theorem lead_one (hl : Lead runs t) (hl' : Lead runs u) (hc : t.1.val = c) (hc' : u.1.val = c) : u = t := lead_ext hl hl' (Fin.ext (hc'.trans hc.symm))

/-- **A unit reads no cell that it writes**, but for the sums that it adds to. -/
theorem own_unit (ha : Celt c r p a) (hb : Celt c r p b) (hw : H.Writes a) (hu : H.SameUnit a b) (ho : (H.operand? b).any (· != .acc) = true) : False := by
  obtain ⟨i3, h1, h2⟩ := hu
  obtain ⟨b1, he1⟩ : ∃ b1, H.ev a = .unit i3 b1 := by unfold issueOf at h1; split at h1 <;> simp at h1; subst h1; exact ⟨_, by assumption⟩
  obtain ⟨b2, he2⟩ : ∃ b1, H.ev b = .unit i3 b1 := by unfold issueOf at h2; split at h2 <;> simp at h2; subst h2; exact ⟨_, by assumption⟩
  have wr : b1.op.writes = true := by simpa [Exec.Writes, acc?, he1] using hw
  have rd : (b2.op.operand?).any (· != .acc) = true := by simpa [operand?, acc?, he2, Op.mapR] using ho
  have issue {op : AsyncOp} (h : ∃ t x i, Doo t x i 0 (.issue op) i3) {op' : AsyncOp} (h' : ∃ t x i, Doo t x i 0 (.issue op') i3) : op = op' := by
    obtain ⟨_, _, _, D⟩ := h; obtain ⟨_, _, _, D'⟩ := h'
    have := D.ev.symm.trans D'.ev
    simp only [Event.own.injEq, Ev.issue.injEq] at this; exact this.2.2.2
  cases hb with
  | grant D => rw [D.ev] at he2; cases he2
  | free D => rw [D.ev] at he2; cases he2
  | score _ he _ _ _ _ _ _ _ hb1 | sum _ he _ _ _ _ _ _ _ _ hb1 => rw [he2] at he; cases he; rcases hb1.oper with h | h <;> rw [h] at rd <;> cases rd
  | st _ he => rw [he2] at he; cases he; cases rd
  | @prob _ _ _ i0 _ _ _ u' _ _ _ _ D' he' _ _ _ _ _ _ _ _ hb2 _ hp' =>
    rw [he2] at he'; cases he'
    cases ha with
    | grant D => rw [D.ev] at he1; cases he1
    | free D => rw [D.ev] at he1; cases he1
    | prob _ he _ _ _ _ _ _ _ _ hb1 => rw [he1] at he; cases he; rw [hb1] at wr; cases wr
    | ld _ he | out _ he => rw [he1] at he; cases he; cases wr
    | score D he _ _ _ _ _ _ _ _ _ hp | sum D he _ _ _ _ _ _ _ _ _ _ hp =>
      rw [he1] at he; cases he
      have := issue ⟨_, _, _, D⟩ ⟨_, _, _, D'⟩
      simp only [AsyncOp.mma.injEq] at this; omega
    | st D he => rw [he1] at he; cases he; cases issue ⟨_, _, _, D⟩ ⟨_, _, _, D'⟩
    | @again _ _ _ _ _ _ _ _ _ _ _ w _ D he => rw [he1] at he; cases he; have := issue ⟨_, _, _, D⟩ ⟨_, _, _, D'⟩; cases w <;> cases this
  | ld D' he' | out D' he' =>
    rw [he2] at he'; cases he'
    cases ha with
    | grant D => rw [D.ev] at he1; cases he1
    | free D => rw [D.ev] at he1; cases he1
    | prob _ he _ _ _ _ _ _ _ _ hb1 => rw [he1] at he; cases he; rw [hb1] at wr; cases wr
    | ld _ he | out _ he => rw [he1] at he; cases he; cases wr
    | score D he | sum D he | st D he => rw [he1] at he; cases he; cases issue ⟨_, _, _, D⟩ ⟨_, _, _, D'⟩
    | @again _ _ _ _ _ _ _ _ _ _ _ w _ D he _ _ _ _ _ _ _ _ _ hb1 =>
      rw [he1] at he; cases he
      cases w
      · obtain ⟨_, h⟩ := hb1; rw [h] at wr; cases wr
      · cases issue ⟨_, _, _, D⟩ ⟨_, _, _, D'⟩
  | @again _ _ _ _ _ _ _ _ _ _ _ w' _ D' he' _ _ _ _ _ _ _ _ _ hb2 =>
    rw [he2] at he'; cases he'
    cases w'
    swap
    · obtain ⟨_, h⟩ := hb2; rw [h] at rd; cases rd
    cases ha with
    | grant D => rw [D.ev] at he1; cases he1
    | free D => rw [D.ev] at he1; cases he1
    | prob _ he _ _ _ _ _ _ _ _ hb1 => rw [he1] at he; cases he; rw [hb1] at wr; cases wr
    | ld _ he | out _ he => rw [he1] at he; cases he; cases wr
    | score D he | sum D he | st D he => rw [he1] at he; cases he; cases issue ⟨_, _, _, D⟩ ⟨_, _, _, D'⟩
    | @again _ _ _ _ _ _ _ _ _ _ _ w _ D he _ _ _ _ _ _ _ _ _ hb1 =>
      rw [he1] at he; cases he
      cases w
      · obtain ⟨_, h⟩ := hb1; rw [h] at wr; cases wr
      · cases issue ⟨_, _, _, D⟩ ⟨_, _, _, D'⟩

variable (hP : ∀ t, P t = runs t)
include hP

/-- **Two works on a cell, the first writing, are in order.** -/
theorem unit_order (ha : Celt c r p a) (hb : Celt c r p b) (hua : IsUnit H a) (hub : IsUnit H b) (hw : H.Writes a) (hu : ¬H.SameUnit a b) : H.BaseCause a b ∨ H.BaseCause b a := by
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
      exact W.in_pipe D D' he he' (by rcases h2 with h | h <;> rw [hop, h] <;> simp [pipes]) (by rcases h2 with h | h <;> rw [hop, h] <;> simp [pipes]) nofun nofun hu
    | @prob t' x' i' i1 b2 t2 j2 h' n' _ _ _ D' he' hc' hl' hx' ht' h1' hj' hh' hn' hb2 hf' hp' =>
      obtain rfl := W.lead_one hl hl' hc hc'
      obtain rfl : h' = h := by omega
      rcases Nat.lt_or_ge ((World.K k q c (world runs c)) t1 + j) ((World.K k q c (world runs c)) t2 + j2) with hlt | hge
      · exact .inl ((W.score_prob hl hc D rfl he hb1.obj hh hj hn (place_of hx) D' rfl ht' h1' hj' (place_of hx') hlt).path (work_edge he' (by rw [hb2]; rfl)))
      · refine .inr (W.piped D' D (lt_place (place_of hx') (place_of hx) ?_) he' he (by rw [hop, hb2]; rfl) nofun).reach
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
      · exact .inr ((W.lane_score (w := false) hP D' he' rfl hc' hw' rfl ht' hj' (place_of hx') (by omega) hl hc D rfl ht hj (place_of hx) hlt).path (work_edge he hb1.obj))
      · refine .inl ((W.to_lane hl D rfl he hb1.obj hc hc' hw' ht' hj' D' rfl (place_of hx') (by omega) hge fun w l pl ha => ?_).path (work_edge he' rfl))
        have := place_of hx; simp only [Entry.place, Prod.mk.injEq] at this
        obtain ⟨e1, e2, e3⟩ := this
        rw [e1, e2, e3]; exact score_due hj hn hh ha
    | @st t' x' i' i1 t2 j2 n' _ _ D' he' hc' hw' hx' ht' hj' hn' hr' hp' =>
      obtain rfl : h = wp t' / 4 := by omega
      rcases Nat.lt_or_ge ((World.K k q c (world runs c)) t2 + j2) ((World.K k q c (world runs c)) t1 + j) with hlt | hge
      · exact .inr ((W.lane_score (w := true) hP D' he' rfl hc' hw' rfl ht' hj' (place_of hx') (by plc) hl hc D rfl ht hj (place_of hx) hlt).path (work_edge he hb1.obj))
      · refine .inl ((W.to_lane hl D rfl he hb1.obj hc hc' hw' ht' hj' D' rfl (place_of hx') (by plc) hge fun w l pl ha => ?_).path (work_edge he' rfl))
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
      · exact .inl ((W.lane_score (w := true) hP D he rfl hc hw1 rfl ht hj (place_of hx) (by plc) hl' hc' D' rfl ht' hj' (place_of hx') hlt).path (work_edge he' hb2.obj))
      · refine .inr ((W.to_lane hl' D' rfl he' hb2.obj hc' hc hw1 ht hj D rfl (place_of hx) (by plc) hge fun w l pl ha => ?_).path (work_edge he rfl))
        have := place_of hx'; simp only [Entry.place, Prod.mk.injEq] at this
        obtain ⟨e1, e2, e3⟩ := this
        rw [e1, e2, e3]; exact score_due hj' hn' hh' ha
    | @prob t' x' i' i1 b2 t2 j2 h' n' _ _ _ D' he' hc' hl' hx' ht' h1' hj' hh' hn' hb2 hf' hp' =>
      obtain rfl : h' = wp t / 4 := by omega
      rcases Nat.lt_or_ge ((World.K k q c (world runs c)) t1 + j) ((World.K k q c (world runs c)) t2 + j2) with hlt | hge
      · exact .inl ((W.store_prob hP D he rfl hc hw1 rfl ht hj (place_of hx) hn hl' hc' D' rfl ht' h1' hj' (place_of hx') (by omega) hlt).path (work_edge he' (by rw [hb2]; rfl)))
      · refine .inr ((W.to_lane hl' D' rfl he' (by rw [hb2]; rfl) hc' hc hw1 ht hj D rfl (place_of hx) (by plc) hge fun w l pl ha => ?_).path (work_edge he rfl))
        have := place_of hx'; simp only [Entry.place, Prod.mk.injEq] at this
        obtain ⟨e1, e2, e3⟩ := this
        rw [e1, e2, e3]; exact sum_due h1' (by plc) hh' le_rfl ha
    | sum D' he' hc' hl' hx' ht' h1' hj' hh' hn' hb2 hf' hp' => omega
    | ld D' he' hc' hw' hx' ht' hj' hn' hr' hp' =>
      obtain rfl := W.lane_ext hc hc' hr hr' (by omega)
      exact W.in_pipe D D' he he' rfl rfl nofun nofun hu
    | st D' he' hc' hw' hx' ht' hj' hn' hr' hp' =>
      obtain rfl := W.lane_ext hc hc' hr hr' (by omega)
      exact W.in_pipe D D' he he' rfl rfl nofun nofun hu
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
      exact W.in_pipe D D' he he' (by rcases h2 with h | h <;> rw [hop, h] <;> simp [pipes]) (by rcases h2 with h | h <;> rw [hop, h] <;> simp [pipes]) nofun nofun hu
    | ld D' he' hc' hw' hx' ht' hj' hn' hr' hp' => omega
    | st D' he' hc' hw' hx' ht' hj' hn' hr' hp' => omega
    | @again t' x' i' i1 t2 j2 h' n' _ p2 p3 w b2 D' he' hc' hw' hx' ht' h1' hj' hh' hn' hs' hb2 hf' hr' hp' =>
      obtain rfl : h' = h := by omega
      have ho2 : b2.op.obj = false := by cases w <;> obtain ⟨_, e⟩ := hb2 <;> rw [e] <;> rfl
      have hop2 : (if w then AsyncOp.tcSt else AsyncOp.tcLd).tcgen05 = true := by cases w <;> rfl
      rcases Nat.lt_or_ge ((World.K k q c (world runs c)) t2 + j2) ((World.K k q c (world runs c)) t1 + j) with hlt | hge
      · refine .inr ((W.lane_sum (w := w) D' he' ho2 hc' hw' hh h1' hj'.le (place_of hx') (a1 := if w then 50 * h' + 25 else 50 * h' + 26) (s2 := if w then p2 else p3) (a2 := 50 * h' + 27) ?_ ?_ ?_ hl hc D rfl ht h1 hj (place_of hx) hlt).path (work_edge he hb1.obj))
        · subst hc'; cases w <;> [exact hs'.2.2; exact hs'.2.1]
        · subst hc'; exact again_in hw' ht' h1' hj' hh
        · rw [ite_eq_left hj']; cases w <;> simp <;> omega
      · exact .inl ((W.sum_again hl hc D rfl he hb1.obj hh h1 (by plc) (place_of hx) hc' hw' D' hop2 ht' h1' hj' (n := 2 * n' + if w then 1 else 0) (by rw [place_of hx', Nat.add_assoc]) (by subst hc'; exact hs'.1) hge).path (work_edge he' ho2))
    | @out t' x' i' i1 t2 h' n' _ _ D' he' hc' hw' hx' ht' hh' hn' hr' hp' =>
      obtain rfl : h' = h := by omega
      rcases Nat.lt_or_ge t2 t1 with hlt | hge
      · subst hc'
        obtain ⟨p1, -, s1, s2⟩ := out_in (k := k) (q := q) (c := t'.1) (Wo := world runs t'.1) (l := ln t') hw' ht' hh
        have := K_le (k := k) (q := q) (c := t'.1) (W := world runs t'.1) hlt
        exact .inr ((W.lane_sum (w := false) D' he' rfl rfl hw' hh (n_pos t2) le_rfl (place_of hx') s1 s2 (by rw [ite_eq_right (by omega)]; omega) hl hc D rfl ht h1 hj (place_of hx) (by omega)).path (work_edge he hb1.obj))
      · exact .inl ((W.sum_out hl hc D rfl he hb1.obj hh hj (by plc) (place_of hx) hc' hw' D' rfl ht' (place_of hx') hge).path (work_edge he' rfl))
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
        refine .inl ((W.lane_sum (w := true) D he ho1 hc hw1 hh h1 hj.le (place_of hx) (a1 := 50 * h' + 25) (a2 := 50 * h' + 27) hs21 ?_ ?_ hl' hc' D' rfl ht' h1' hj' (place_of hx') hlt).path (work_edge he' hb2.obj))
        · subst hc; exact again_in hw1 ht h1 hj hh
        · rw [ite_eq_left hj]; simp; omega
      · exact .inr ((W.sum_again hl' hc' D' rfl he' hb2.obj hh h1' (by plc) (place_of hx') hc hw1 D rfl ht h1 hj (n := 2 * n + 1) (by rw [place_of hx]; simp [Nat.add_assoc]) (by subst hc; exact hs.1) hge).path (work_edge he ho1))
    | @again t' x' i' i1 t2 j2 h' n' _ _ _ w b2 D' he' hc' hw' hx' ht' h1' hj' hh' hn' hs' hb2 hf' hr' hp' =>
      obtain rfl := W.lane_ext hc hc' hr hr' (by omega)
      refine W.in_pipe D D' he he' ?_ ?_ nofun (by cases w <;> nofun) hu <;> cases w <;> obtain ⟨_, e⟩ := hb2 <;> rw [hop, e] <;> rfl
    | out D' he' hc' hw' hx' ht' hh' hn' hr' hp' =>
      obtain rfl := W.lane_ext hc hc' hr hr' (by omega)
      exact W.in_pipe D D' he he' (by rw [hop]; rfl) (by rw [hop]; rfl) nofun nofun hu

/-- What is granted comes before the work on it. -/
theorem cel_first (hb : Celt c r p b) (hub : IsUnit H b) {b1 : Access Loc Empty .thread} (D : Doo u x i j (.acc b1) a) (hx : x.act = .alloc s) (hc : u.1.val = c) : H.BaseCause a b := by
  obtain ⟨i9, b9, h9⟩ := hub
  have go {t : Thread k} {x' : Item} {i' : Nat} {op : AsyncOp} {i1 : E} {b2 : Access Loc E .unit} (hc' : t.1.val = c) (hw : wp t ≤ 12) (D' : Doo t x' i' 0 (.issue op) i1) (hop : op.tcgen05 = true) (he : H.ev b = .unit i1 b2) (ho : b2.op.obj = false) {a1 a2 a3 : Nat}
      (hf : (⟨a1 + 1, a2, a3, .fence .tcAfter⟩ : Entry) ∈ prog k q c (world runs c) (wp t) (ln t)) (h2 : (⟨a1 + 1, a2, a3, .fence .tcAfter⟩ : Entry).lt x'.toEntry) : H.BaseCause a b := by
    subst hc'
    exact (W.grant_work hP D hx (Fin.ext hc.symm) hw D' hop hf h2).path (work_edge he ho)
  cases hb with
  | grant D' => rw [D'.ev] at h9; cases h9
  | free D' => rw [D'.ev] at h9; cases h9
  | @score t x' i' i1 b2 t1 j h n _ D' he hc' hl hx' ht hj hh hn hb2 hf hp =>
    by_cases h0 : j = 0
    · subst h0
      refine go hc' hl.1.le D' rfl he hb2.obj (a1 := t1) (a2 := 0) (a3 := 1) ?_ (lt_place rfl (place_of hx') (.inr ⟨rfl, .inr ⟨rfl, by unfold sAt; simp; try plc⟩⟩))
      refine in12 hl.1 ht (.inl ⟨0, hj, ?_⟩)
      unfold part12; dsimp only; rw [ite_eq_left rfl]; mm
    · refine go hc' hl.1.le D' rfl he hb2.obj (a1 := t1) (a2 := j) (a3 := 1) ?_ (lt_place rfl (place_of hx') (.inr ⟨rfl, .inr ⟨rfl, by unfold sAt; rw [ite_eq_right h0]; plc⟩⟩))
      refine in12 hl.1 ht (.inl ⟨j, hj, ?_⟩)
      unfold part12; dsimp only; rw [ite_eq_right h0]; mm
  | @prob t x' i' i1 b2 t1 j h n _ _ _ D' he hc' hl hx' ht h1 hj hh hn hb2 hf hp =>
    exact go hc' hl.1.le D' rfl he (by rw [hb2]; rfl) (weigh_in hl.1 ht h1 hj hh).2.1 (lt_place rfl (place_of hx') (.inr ⟨rfl, .inr ⟨rfl, by plc⟩⟩))
  | @sum t x' i' i1 b2 t1 j h n _ D' he hc' hl hx' ht h1 hj hh hn hb2 hf hp =>
    exact go hc' hl.1.le D' rfl he hb2.obj (weigh_in hl.1 ht h1 hj hh).2.1 (lt_place rfl (place_of hx') (.inr ⟨rfl, .inr ⟨rfl, by plc⟩⟩))
  | ld D' he hc' hw hx' ht hj hn hr hp =>
    obtain ⟨_, _, _, _, h1, -⟩ := soft_in (k := k) (q := q) (Wo := world runs c) hw ht hj
    exact go hc' (by plc) D' rfl he rfl h1 (lt_place rfl (place_of hx') (.inr ⟨rfl, .inr ⟨rfl, by plc⟩⟩))
  | st D' he hc' hw hx' ht hj hn hr hp =>
    obtain ⟨_, _, _, _, h1, -⟩ := soft_in (k := k) (q := q) (Wo := world runs c) hw ht hj
    exact go hc' (by plc) D' rfl he rfl h1 (lt_place rfl (place_of hx') (.inr ⟨rfl, .inr ⟨rfl, by plc⟩⟩))
  | @again t x' i' i1 t1 j h n _ _ _ w b2 D' he hc' hw hx' ht h1 hj hh hn hs hb2 hf hr hp =>
    have ho2 : b2.op.obj = false := by cases w <;> obtain ⟨_, e⟩ := hb2 <;> rw [e] <;> rfl
    subst hc'
    exact go rfl (by plc) D' (by cases w <;> rfl) he ho2 hs.1 (lt_place rfl (place_of hx') (.inr ⟨rfl, .inr ⟨rfl, by plc⟩⟩))
  | out D' he hc' hw hx' ht hh hn hr hp =>
    obtain ⟨_, h1, -, -⟩ := out_in (k := k) (q := q) (Wo := world runs c) hw ht hh
    exact go hc' (by plc) D' rfl he rfl h1 (lt_place rfl (place_of hx') (.inr ⟨rfl, .inr ⟨rfl, by plc⟩⟩))

/-- What is freed was worked on before. -/
theorem cel_last (ha : Celt c r p a) (hua : IsUnit H a) {y1 : Access Loc Empty .thread} (D' : Doo t x' i' j' (.acc y1) f) (hx : x'.act = .dealloc s) (hy : tcEv (.acc y1) = true) (hc : t.1.val = c) : H.BaseCause a f := by
  obtain ⟨i9, b9, h9⟩ := hua
  -- the first lane of warp 8, past the wait for a tile's sums
  have made {v : Thread k} {x : Item} {i : Nat} {op : AsyncOp} {i0 : E} {b1 : Access Loc E .unit} {t1 h : Nat} (hl : Lead runs v) (hcv : v.1.val = c) (D : Doo v x i 0 (.issue op) i0) (hop : op.committed = true) (he : H.ev a = .unit i0 b1) (ho : b1.op.obj = false) (hh : h < 2) (ht : t1 < (world runs c).T)
      (hpl : ∀ w l pl, Arrives_ k q c (world runs c) w l (.sd h) t1 0 pl → x.t < pl.1 ∨ x.t = pl.1 ∧ (x.j < pl.2.1 ∨ x.j = pl.2.1 ∧ x.s < pl.2.2)) : H.BaseCause a f := by
    subst hc
    obtain ⟨u, hu, hu2⟩ : ∃ u : Thread k, u.1 = t.1 ∧ u.2.val = 256 := ⟨(t.1, ⟨256, by rw [W.set.nthreads]; decide⟩), rfl, rfl⟩
    have hw : 8 ≤ wp u ∧ wp u < 12 := by have : wp u = u.2.val / 32 := rfl; omega
    refine W.work_free hP D' hx hy hu (by omega) fun xa ia ja ya a' Da hya hxa => ?_
    have hwd : wld runs u = world runs t.1 := wld_eq hu
    have hen := Waits_.sd (k := k) (q := q) (c := t.1) (W := world runs t.1) (l := ln u) (u := h) hw ht hh
    rw [← hwd, ← hu] at hen
    obtain ⟨xw, iw, yw, b', hxw, hi, Dw, htc⟩ := W.waited Da hen (lt_place (y := xa.toEntry) rfl rfl (by rw [hxa, hwd]; dsimp only; omega))
    refine (W.made hl D hop he ho (Fin.ext (by rw [hu, hcv])) (by rw [hxw]; exact hen) Dw (n := t1) (by omega) (.inr ⟨_, rfl⟩) fun w l pl ha => hpl w l pl ?_).path (W.path Dw Da (.inl hi) htc (Da.tc.trans hya))
    rw [hcv, show wld runs v = world runs t.1 by unfold wld; rw [Fin.ext hcv]] at ha; exact ha
  -- a lane's own
  have own {v : Thread k} {x : Item} {i : Nat} {i0 : E} {b1 : Access Loc E .unit} {w : Bool} {t1 j a1 a2 s2 : Nat} (hcv : v.1.val = c) (hw : wp v ≤ 12) (D : Doo v x i 0 (.issue (if w then .tcSt else .tcLd)) i0) (he : H.ev a = .unit i0 b1) (ho : b1.op.obj = false) (ht : t1 < (world runs c).T)
      (h1 : (⟨t1 + 1, j, a1, .tcwait s2 w⟩ : Entry) ∈ prog k q c (world runs c) (wp v) (ln v)) (h2 : (⟨t1 + 1, j, a2, .fence .tcBefore⟩ : Entry) ∈ prog k q c (world runs c) (wp v) (ln v)) (h3 : x.toEntry.lt ⟨t1 + 1, j, a1, .tcwait s2 w⟩) (h4 : a1 < a2) (h12 : wp v ≠ 12) : H.BaseCause a f := by
    subst hcv
    refine W.work_free hP D' hx hy (u := v) (Fin.ext hc.symm) (by have : v.2.val / 32 = wp v := rfl; omega) fun xa ia ja ya a' Da hya hxa => W.out D he ho h1 h2 h3 h4 Da hya (lt_place (y := xa.toEntry) rfl rfl (by rw [hxa]; dsimp only [wld]; omega))
  cases ha with
  | grant D => rw [D.ev] at h9; cases h9
  | free D => rw [D.ev] at h9; cases h9
  | @score v x i i0 b1 t1 j h n _ D he hcv hl hx1 ht hj hh hn hb1 hf hp =>
    refine made (h := h) hl hcv D rfl he hb1.obj hh ht fun w l pl ha => ?_
    have := place_of hx1; simp only [Entry.place, Prod.mk.injEq] at this
    obtain ⟨e1, e2, e3⟩ := this
    rw [e1, e2, e3]; exact scores_due hj ha
  | @prob v x i i0 b1 t1 j h n _ _ _ D he hcv hl hx1 ht h1 hj hh hn hb1 hf hp =>
    refine made (h := h) hl hcv D rfl he (by rw [hb1]; rfl) hh ht fun w l pl ha => ?_
    have := place_of hx1; simp only [Entry.place, Prod.mk.injEq] at this
    obtain ⟨e1, e2, e3⟩ := this
    rw [e1, e2, e3]; exact sums_due hj (by plc) hh ha
  | @sum v x i i0 b1 t1 j h n _ D he hcv hl hx1 ht h1 hj hh hn hb1 hf hp =>
    refine made (h := h) hl hcv D rfl he hb1.obj hh ht fun w l pl ha => ?_
    have := place_of hx1; simp only [Entry.place, Prod.mk.injEq] at this
    obtain ⟨e1, e2, e3⟩ := this
    rw [e1, e2, e3]; exact sums_due hj (by plc) hh ha
  | ld D he hcv hw hx1 ht hj hn hr hp =>
    obtain ⟨_, _, _, _, -, -, -, -, s1, s2, -⟩ := soft_in (k := k) (q := q) (Wo := world runs c) hw ht hj
    exact own (w := false) hcv (by plc) D he rfl ht s1 s2 (lt_place (place_of hx1) rfl (.inr ⟨rfl, .inr ⟨rfl, by plc⟩⟩)) (by plc) (by plc)
  | st D he hcv hw hx1 ht hj hn hr hp =>
    obtain ⟨_, _, _, _, -, -, -, s1, -, s2, -⟩ := soft_in (k := k) (q := q) (Wo := world runs c) hw ht hj
    exact own (w := true) hcv (by plc) D he rfl ht s1 s2 (lt_place (place_of hx1) rfl (.inr ⟨rfl, .inr ⟨rfl, by plc⟩⟩)) (by plc) (by plc)
  | @again v x i i0 t1 j h n _ p2 p3 w b1 D he hcv hw hx1 ht h1 hj hh hn hs hb1 hf hr hp =>
    have ho1 : b1.op.obj = false := by cases w <;> obtain ⟨_, e⟩ := hb1 <;> rw [e] <;> rfl
    subst hcv
    refine own (w := w) (a1 := if w then 50 * h + 25 else 50 * h + 26) (s2 := if w then p2 else p3) rfl (by plc) D he ho1 ht ?_ (again_in hw ht h1 hj hh) (lt_place (place_of hx1) rfl (.inr ⟨rfl, .inr ⟨rfl, by plc⟩⟩)) (by plc) (by plc)
    cases w <;> [exact hs.2.2; exact hs.2.1]
  | out D he hcv hw hx1 ht hh hn hr hp =>
    obtain ⟨_, -, s1, s2⟩ := out_in (k := k) (q := q) (Wo := world runs c) hw ht hh
    exact own (w := false) hcv (by plc) D he rfl ht s1 s2 (lt_place (place_of hx1) rfl (.inr ⟨rfl, .inr ⟨rfl, by plc⟩⟩)) (by plc) (by plc)

theorem cel_kind (h : Celt c r p e) : IsUnit H e ∨ (∃ t x i s v b, Doo t x i 3 (.acc ⟨cells c, .rmw .weak (.alloc b 16) none v⟩) e ∧ x.act = .alloc s ∧ ln t = 0 ∧ t.1.val = c) ∨ ∃ t x i s v, Doo t x i 2 (.acc ⟨cells c, .rmw .weak (.dealloc 0 0 16) none v⟩) e ∧ x.act = .dealloc s ∧ ln t = 0 ∧ t.1.val = c := by
  cases h with
  | grant D hx h0 hc => exact .inr (.inl ⟨_, _, _, _, _, _, D, hx, h0, hc⟩)
  | free D hx h0 hc => exact .inr (.inr ⟨_, _, _, _, _, D, hx, h0, hc⟩)
  | score D he | prob D he | sum D he | ld D he | st D he | again D he | out D he => exact .inl ⟨_, _, he⟩

/-- The freeing comes after the grant. -/
theorem grant_free {b1 b2 : Access Loc Empty .thread} (D : Doo t x i j (.acc b1) a) (hx : x.act = .alloc s) (h0 : ln t = 0) {s' : Nat} (D' : Doo u x' i' j' (.acc b2) b) (hx' : x'.act = .dealloc s') (h0' : ln u = 0) (hc : t.1.val = u.1.val) : H.BaseCause a b := by
  have h1 := W.rare_ D; have h2 := W.rare_ D'
  unfold Rarely at h1 h2; rw [hx] at h1; rw [hx'] at h2
  obtain rfl := thr_ext hc (h1.1.trans h2.1.symm) (h0.trans h0'.symm)
  exact .of_po_acc (W.po_ D D' (.inl (W.lt_ D D' (lt_place h1.2 h2.2 (by plc))))) D.ev D'.ev

/-- There is one grant and one freeing. -/
theorem grant_one {v v' : Val} {b0 b0' s' : Nat} (D : Doo t x i 3 (.acc ⟨cells c, .rmw .weak (.alloc b0 16) none v⟩) a) (hx : x.act = .alloc s) (h0 : ln t = 0) (hc : t.1.val = c) (D' : Doo u x' i' 3 (.acc ⟨cells c, .rmw .weak (.alloc b0' 16) none v'⟩) b) (hx' : x'.act = .alloc s') (h0' : ln u = 0) (hc' : u.1.val = c) : a = b := by
  have h1 := W.rare_ D; have h2 := W.rare_ D'
  unfold Rarely at h1 h2; rw [hx] at h1; rw [hx'] at h2
  obtain rfl := thr_ext (hc.trans hc'.symm) (h1.1.trans h2.1.symm) (h0.trans h0'.symm)
  obtain ⟨⟨rc, hs⟩, e1⟩ := D; obtain ⟨⟨rc', hs'⟩, e2⟩ := D'
  obtain ⟨rfl, rfl⟩ := W.one hs.came hs'.came (h1.2.trans h2.2.symm)
  refine W.one_ev hP hs.rec_ e1 e2 fun st j1 j2 g1 g2 g3 => ?_
  have hd := hs.is
  unfold Is at hd; rw [hx] at hd
  cases hd with
  | allocLane hl => exact (hl h0).elim
  | allocLead hl hb =>
    simp [met] at g1; subst g1
    rcases j1 with _ | j1 <;> rcases j2 with _ | j2 <;> simp at g2 g3; rfl
theorem free_one {v v' : Val} {s' : Nat} (D : Doo t x i 2 (.acc ⟨cells c, .rmw .weak (.dealloc 0 0 16) none v⟩) a) (hx : x.act = .dealloc s) (h0 : ln t = 0) (hc : t.1.val = c) (D' : Doo u x' i' 2 (.acc ⟨cells c, .rmw .weak (.dealloc 0 0 16) none v'⟩) b) (hx' : x'.act = .dealloc s') (h0' : ln u = 0) (hc' : u.1.val = c) : a = b := by
  have h1 := W.rare_ D; have h2 := W.rare_ D'
  unfold Rarely at h1 h2; rw [hx] at h1; rw [hx'] at h2
  obtain rfl := thr_ext (hc.trans hc'.symm) (h1.1.trans h2.1.symm) (h0.trans h0'.symm)
  obtain ⟨⟨rc, hs⟩, e1⟩ := D; obtain ⟨⟨rc', hs'⟩, e2⟩ := D'
  obtain ⟨rfl, rfl⟩ := W.one hs.came hs'.came (h1.2.trans h2.2.symm)
  refine W.one_ev hP hs.rec_ e1 e2 fun st j1 j2 g1 g2 g3 => ?_
  have hne : ∀ c', [Loc.alloc c' 1] ≠ cells c := fun c' h => by
    have : Loc.alloc c' 1 ∈ cells c := by rw [← h]; exact .head _
    obtain ⟨_, -, _, -, h⟩ := in_cells.1 this; cases h
  have hd := hs.is
  unfold Is at hd; rw [hx] at hd
  cases hd with
  | dealloc =>
    rw [ite_eq_left h0] at g1
    simp [met] at g1; subst g1
    rcases j1 with _ | _ | j1 <;> rcases j2 with _ | _ | j2 <;> simp [hne] at g2 g3 <;> rfl

/-- **Two uses of a cell, one a write, are in order.** -/
theorem cel_order (ha : Celt c r p a) (hb : Celt c r p b) (hw : H.Writes a) (hne : a ≠ b) (hu : ¬H.SameUnit a b) : H.BaseCause a b ∨ H.BaseCause b a := by
  rcases W.cel_kind hP ha with hua | ⟨t, x, i, s, v, b0, D, hx, h0, hc⟩ | ⟨t, x, i, s, v, D, hx, h0, hc⟩ <;> rcases W.cel_kind hP hb with hub | ⟨t', x', i', s', v', b0', D', hx', h0', hc'⟩ | ⟨t', x', i', s', v', D', hx', h0', hc'⟩
  · exact W.unit_order hP ha hb hua hub hw hu
  · exact .inr (W.cel_first hP ha hua D' hx' hc')
  · exact .inl (W.cel_last hP ha hua D' hx' rfl hc')
  · exact .inl (W.cel_first hP hb hub D hx hc)
  · exact (hne (W.grant_one hP D hx h0 hc D' hx' h0' hc')).elim
  · exact .inl (W.grant_free hP D hx h0 D' hx' h0' (hc.trans hc'.symm))
  · exact .inr (W.cel_last hP hb hub D hx rfl hc)
  · exact .inr (W.grant_free hP D' hx' h0' D hx h0 (hc'.trans hc.symm))
  · exact (hne (W.free_one hP D hx h0 hc D' hx' h0' hc')).elim
end Play
end Lachesis.FA4Causal
