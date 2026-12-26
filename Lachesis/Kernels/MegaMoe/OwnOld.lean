import Kernels.MegaMoe.OwnGone

/-! # The warps' places for rows: safe in their first use -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World Exec.Ring

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C}
namespace World

theorem _root_.Lachesis.MegaMoe.RowUse.writes {c o i δ : Nat} {wr : Bool} {e e0 : W.E} {t : Thread k} {b : Access Loc W.E .unit} (U : RowUse W c o wr e e0 t i δ b) : (W.H.Writes e ↔ wr = true) ∧ (W.H.Reads e ↔ wr = false) := by
  have h := U.how
  have hev := U.mem.ev
  rcases b with ⟨fp, op⟩
  cases wr
  · simp only [Bool.false_eq_true, ite_false] at h
    obtain ⟨-, -, v, h⟩ := h
    subst h
    simp [Exec.Writes, Exec.Reads, Exec.acc?, hev, Op.writes, Op.reads]
  · simp only [ite_true] at h
    obtain ⟨-, -, r, h, -⟩ := h
    subst h
    simp [Exec.Writes, Exec.Reads, Exec.acc?, hev, Op.writes, Op.reads]

/-- Uses of one place are by one warp, of one half of its place. -/
theorem _root_.Lachesis.MegaMoe.RowUse.same {c o i i' δ δ' : Nat} {wr wr' : Bool} {e e0 e' e0' : W.E} {t t' : Thread k} {b b' : Access Loc W.E .unit} (U : RowUse W c o wr e e0 t i δ b) (V : RowUse W c o wr' e' e0' t' i' δ' b') : Mate t t' ∧ δ = δ' := by
  have h1 := U.low; have h2 := U.high; have h3 := V.low; have h4 := V.high; have h5 := U.half; have h6 := V.half
  unfold rowAt at *
  exact ⟨⟨Fin.ext (U.cta.trans V.cta.symm), by omega⟩, by omega⟩

/-- A later turn's use is after an earlier one. -/
theorem turn_order {N : Nat → Nat} (TN : Totals W N) {c o i i' δ δ' : Nat} {wr wr' : Bool} {e e0 e' e0' : W.E} {t t' : Thread k} {b b' : Access Loc W.E .unit} (U : RowUse W c o wr e e0 t i δ b) (V : RowUse W c o wr' e' e0' t' i' δ' b') (hne : e ≠ e') (h : trn W t i < trn W t' i') : W.H.Cause e e' := by
  obtain ⟨-, y, he0⟩ := V.at_
  obtain ⟨i2, h1, h2, h3⟩ := visit_no h
  exact U.mem.cause V.mem hne (turn_gone TN U (U.same V).1 he0 V.mem.plain h1 (.inl h2) h3)

/-- In a turn the copy out is after the copy in. -/
theorem in_out {N : Nat → Nat} (TN : Totals W N) {c o i i' δ δ' : Nat} {e e0 e' e0' : W.E} {t t' : Thread k} {b b' : Access Loc W.E .unit} (U : RowUse W c o true e e0 t i δ b) (V : RowUse W c o false e' e0' t' i' δ' b') (hne : e ≠ e') (h : trn W t i = trn W t' i') : W.H.Cause e e' := by
  have hv := V.how
  simp only [Bool.false_eq_true, ite_false] at hv
  obtain ⟨q, h1, h2⟩ := out_waited TN hv.1 hv.2.1 V.mem.plain
  obtain ⟨m, -⟩ := U.same V
  rw [V.cta, ← m.2, ← h] at h1
  obtain ⟨s, h3, h4⟩ := in_heard TN U h1
  exact U.mem.cause V.mem hne (h3.reach.path (h4.trans h2))

/-- One copy in a turn writes a place. -/
theorem row_in_one {N : Nat → Nat} (TN : Totals W N) {c o i i' δ δ' : Nat} {e e0 e' e0' : W.E} {t t' : Thread k} {b b' : Access Loc W.E .unit} (U : RowUse W c o true e e0 t i δ b) (V : RowUse W c o true e' e0' t' i' δ' b') (h : trn W t i = trn W t' i') : e = e' := by
  obtain ⟨m, rfl⟩ := U.same V
  have hu := U.how; have hv := V.how
  simp only [ite_true] at hu hv
  obtain ⟨hx, he0, r, hop, -⟩ := hu
  obtain ⟨hx', he0', r', hop', -⟩ := hv
  have hpc : W.pc t i = W.pc t' i' := by
    have a1 : ¬(W.pc t i = 438 ∧ W.pc t' i' = 700) := fun h' => one_kind m U.lt V.lt U.past V.past (by omega) (by omega) h
    have a2 : ¬(W.pc t i = 700 ∧ W.pc t' i' = 438) := fun h' => one_kind m.symm V.lt U.lt V.past U.past (by omega) (by omega) h.symm
    simp only [pullIn, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hx hx'
    omega
  obtain ⟨K, hK⟩ : ∃ K, (W.pc t i, K) ∈ lone1 ++ lone2 := by
    simp only [pullIn, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hx
    rcases hx with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h]
    · exact ⟨429, by decide⟩
    · exact ⟨691, by decide⟩
    · exact ⟨707, by decide⟩
  obtain ⟨rfl, rfl⟩ := lone_one m hK U.lt V.lt U.past V.past rfl hpc.symm h
  obtain ⟨-, -, b0, ls, ld, rr, w, u0, u1, g1, g2, -, -, -, g6, -⟩ := in_events TN hx he0
  obtain rfl := b0 he0'
  have key : ∀ {x : W.E} {bx : Access Loc W.E .unit} {rx : W.E}, W.H.ev x = .unit e0' bx → bx.op = .copy rx → x = w := fun {x bx rx} h1 h2 => by
    rcases g6 h1 with rfl | rfl | h
    · rw [g1] at h1; cases h1; cases h2
    · rfl
    · rw [h] at h2; cases h2
  exact (key U.mem.ev hop).trans (key V.mem.ev hop').symm

theorem row_not_late {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hb : 425 ≤ W.pc t i ∧ W.pc t i < 555 ∨ 687 ≤ W.pc t i ∧ W.pc t i < 827) : cnt (W.st t) 5430 i = 0 := by
  have := (W.way t).pot c0 hi.le (a := 0) ((W.way t).pc_lt hi) (body_tab _ (by change W.pc t i < 900; omega) (by change 425 ≤ W.pc t i ∧ W.pc t i < 575 ∨ 687 ≤ W.pc t i ∧ W.pc t i < 847; omega)).1
  simp only [weigh, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at this; omega

/-- **A warp's place for rows is safe in its first use.** -/
theorem row_old {N : Nat → Nat} (TN : Totals W N) (c o : Nat) (h1 : 1024 ≤ o) (h2 : o < 17408) : SafeOld W c o where
  data := fun {e} hold hm hl => by
    obtain ⟨wr, e0, t, i, δ, b, U⟩ := row_use TN hold hm hl h1 h2
    have hev := U.mem.ev
    have h := U.how
    refine ⟨by simp [Exec.obj, Exec.acc?, hev, U.mem.obj], ?_, fun hw _ => ?_⟩
    · cases wr
      · simp only [Bool.false_eq_true, ite_false] at h
        obtain ⟨-, -, v, h⟩ := h
        rcases b with ⟨fp, op⟩
        subst h
        exact (Data.unit_read hev).2.2
      · simp only [ite_true] at h
        obtain ⟨-, -, r, h, -⟩ := h
        rcases b with ⟨fp, op⟩
        subst h
        intro op hop _
        simp only [Exec.acc?, hev, Option.mem_def, Option.some.injEq] at hop
        subst hop; rfl
    · obtain rfl := U.writes.1.1 hw
      simp only [ite_true] at h
      obtain ⟨-, -, r, h, n, hn⟩ := h
      rcases b with ⟨fp, op⟩
      subst h
      exact ⟨n, by simp only [Exec.wv, hev, Exec.acc?]; exact hn⟩
  order := fun {a b} ha hb hne hw hm hla hlb _ => by
    obtain ⟨wa, a0, t, i, δ, ba, U⟩ := row_use TN ha (.inr hw) hla h1 h2
    obtain ⟨wb, b0, t', i', δ', bb, V⟩ := row_use TN hb hm hlb h1 h2
    obtain rfl := U.writes.1.1 hw
    right
    rcases Nat.lt_trichotomy (trn W t i) (trn W t' i') with h | h | h
    · exact .inl (turn_order TN U V hne h)
    · cases wb
      · exact .inl (in_out TN U V hne h)
      · exact (hne (row_in_one TN U V h)).elim
    · exact .inr (.inl (turn_order TN V U (Ne.symm hne) h))
  cover := fun {e} ho hr hl => by
    classical
    obtain ⟨wr, e0, t, i, δ, b, U⟩ := row_use TN ho (.inl hr) hl h1 h2
    obtain rfl := U.writes.2.1 hr
    have h := U.how
    simp only [Bool.false_eq_true, ite_false] at h
    obtain ⟨hx, he0, -⟩ := h
    have hb := row_body (.inr hx)
    obtain ⟨q, hq, hqe⟩ := out_waited TN hx he0 U.mem.plain
    rw [U.cta] at hq
    obtain ⟨z, L⟩ := pull_rules TN U.four he0 (by omega) U.cta
    have hal : W.pc t i = 823 → ¬Alone W c (wp t) (trn W t i) := fun h ⟨u, j, g1, g2, g3, g4, g5, g6, g7⟩ =>
      one_kind (t := u) (u := t) ⟨Fin.ext (g1.trans U.cta.symm), g2⟩ g3 U.lt g4 U.past ⟨g5, g6⟩ (by omega) g7
    obtain ⟨p, hp, hsl⟩ : ∃ p, (δ = 0 ∧ p = 1 ∨ δ = 2048 ∧ p = 2) ∧ p < ((pullP W c (wp t)).mode () (trn W t i)).slots := by
      simp only [pullOut, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hx
      rcases hx with ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩
      · refine ⟨1, .inl ⟨h', rfl⟩, ?_⟩
        change 1 < 1 + (if Alone W c (wp t) (trn W t i) then [2048] else [2048, 2048]).length
        split <;> decide
      · refine ⟨1, .inl ⟨h', rfl⟩, ?_⟩
        change 1 < 1 + (if Alone W c (wp t) (trn W t i) then [2048] else [2048, 2048]).length
        split <;> decide
      · refine ⟨2, .inr ⟨h', rfl⟩, ?_⟩
        change 2 < 1 + (if Alone W c (wp t) (trn W t i) then [2048] else [2048, 2048]).length
        rw [ite_eq_right (hal h)]; decide
    obtain ⟨a, ⟨t', i', a1, x, i0, g1, g2, g3, g4, g5, hs, hA⟩, -, -⟩ := ((L.rules.good W.ha q).wait hq).reached _ (Nat.lt_succ_self _) p hsl
    have hin : (W.pc t' i', δ) ∈ pullIn ∧ a1 = 0 := by
      simp only [pullSeat, pullIn, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hs ⊢; omega
    obtain ⟨hin, rfl⟩ := hin
    obtain ⟨j, y, hroot⟩ := hA.hit.root
    obtain ⟨rfl, rfl, -, ls, ld, r, w, u0, u1, k1, k2, k3, k4, k5, -, -⟩ := in_events TN hin hroot
    have hb' := row_body (.inl hin)
    have hin_o : sm c o ∈ ld := by
      have h3 := k5 o (by rw [g2]; exact U.low) (by rw [g2]; exact U.high)
      rwa [show t'.1.val = c from g1] at h3
    have hwl : W.H.In w (sm c o) := by unfold Exec.In Exec.fp; rw [k2]; exact hin_o
    have hww : W.H.Writes w := by simp [Exec.Writes, Exec.acc?, k2, Op.writes]
    have hold : Old W w := ⟨t', i', ⟨i0, _, _, hroot, .inr (by simp [Exec.issueOf, k2])⟩, row_not_late g3 hb'⟩
    obtain ⟨wr', e0', t2, i2, δ2, b2, V⟩ := row_use TN hold (.inr hww) hwl h1 h2
    obtain rfl := V.writes.1.1 hww
    have hwe : w ≠ e := by rintro rfl; have := U.writes.1.1 hww; cases this
    have ht : trn W t2 i2 = trn W t i := by
      obtain ⟨-, y2, h3⟩ := V.at_
      have h4 := V.mem.ev; rw [k2] at h4
      injection h4 with h4 _; subst h4
      rw [hroot] at h3; cases h3; exact g5
    refine ⟨w, hold, hww, ?_, hwl, hwe, in_out TN V U hwe ht⟩
    rintro ⟨_, _, h⟩; rw [k2] at h; cases h
  life := fun _ {e} ho hr => by
    exfalso
    obtain ⟨hmo, hl, -, hne⟩ := hr
    obtain ⟨wr, e0, t, i, δ, b, U⟩ := row_use TN ho hmo hl h1 h2
    obtain ⟨-, y, he0⟩ := U.at_
    refine hne ?_
    rw [(home_sm W c o).1]
    unfold Exec.originCta; rw [U.mem.ev]; exact (cta_own he0).trans U.cta
  over := fun {a e t i j y} ha hm hl hc hw h5430 he htc => by
    obtain ⟨wr, e0, t2, i2, δ, b, U⟩ := row_use TN ha hm hl h1 h2
    exact rows_gone TN U hc hw he htc h5430
end World
end Lachesis.MegaMoe
