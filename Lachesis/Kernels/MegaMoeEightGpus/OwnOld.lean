import Kernels.MegaMoeEightGpus.OwnGone

/-! # The warps' places for rows: safe in their first use -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World Exec.Ring

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C}
namespace World

theorem _root_.Lachesis.MegaMoeEightGpus.RowUse.writes {c o i : Nat} {wr : Bool} {e e0 : W.E} {t : Thread k} {b : Access Loc W.E .unit} (U : RowUse W c o wr e e0 t i b) : (W.H.Writes e ↔ wr = true) ∧ (W.H.Reads e ↔ wr = false) := by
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

/-- Uses of one place are by one warp. -/
theorem _root_.Lachesis.MegaMoeEightGpus.RowUse.same {c o i i' : Nat} {wr wr' : Bool} {e e0 e' e0' : W.E} {t t' : Thread k} {b b' : Access Loc W.E .unit} (U : RowUse W c o wr e e0 t i b) (V : RowUse W c o wr' e' e0' t' i' b') : Mate t t' := by
  have h1 := U.low; have h2 := U.high; have h3 := V.low; have h4 := V.high
  unfold rowAt at *
  exact ⟨Fin.ext (U.cta.trans V.cta.symm), by omega⟩

/-- A later turn's use is after an earlier one. -/
theorem turn_order (TN : ToldAll W) {c o i i' : Nat} {wr wr' : Bool} {e e0 e' e0' : W.E} {t t' : Thread k} {b b' : Access Loc W.E .unit} (U : RowUse W c o wr e e0 t i b) (V : RowUse W c o wr' e' e0' t' i' b') (hne : e ≠ e') (h : trn W t i < trn W t' i') : W.H.Cause e e' := by
  obtain ⟨-, y, he0⟩ := V.at_
  obtain ⟨i2, h1, h2, h3⟩ := visit_no h
  exact U.mem.cause V.mem hne (turn_gone TN U (U.same V) he0 V.mem.plain h1 h2 h3)

/-- In a turn the copy out is after the copy in. -/
theorem in_out (TN : ToldAll W) {c o i i' : Nat} {e e0 e' e0' : W.E} {t t' : Thread k} {b b' : Access Loc W.E .unit} (U : RowUse W c o true e e0 t i b) (V : RowUse W c o false e' e0' t' i' b') (hne : e ≠ e') (h : trn W t i = trn W t' i') : W.H.Cause e e' := by
  have hv := V.how
  simp only [Bool.false_eq_true, ite_false] at hv
  obtain ⟨q, h1, h2⟩ := out_waited TN hv.1 hv.2.1 V.mem.plain
  rw [V.cta, ← (U.same V).2, ← h] at h1
  obtain ⟨s, h3, h4⟩ := in_heard TN U h1
  exact U.mem.cause V.mem hne (h3.reach.path (h4.trans h2))

/-- One copy in a turn writes a place. -/
theorem row_in_one (TN : ToldAll W) {c o i i' : Nat} {e e0 e' e0' : W.E} {t t' : Thread k} {b b' : Access Loc W.E .unit} (U : RowUse W c o true e e0 t i b) (V : RowUse W c o true e' e0' t' i' b') (h : trn W t i = trn W t' i') : e = e' := by
  have hu := U.how; have hv := V.how
  simp only [ite_true] at hu hv
  obtain ⟨hx, he0, r, hop, -⟩ := hu
  obtain ⟨hx', he0', r', hop', -⟩ := hv
  obtain ⟨rfl, rfl⟩ := lone_one (U.same V) (p := 680) (K := 662) (by decide) U.lt V.lt U.past V.past hx hx' h
  obtain ⟨-, -, b0, q, oq, ld, rr, w, u0, u1, -, -, -, g1, g2, -, -, g6, -⟩ := in_events TN hx he0
  obtain rfl := b0 he0'
  have key : ∀ {x : W.E} {bx : Access Loc W.E .unit} {rx : W.E}, W.H.ev x = .unit e0' bx → bx.op = .copy rx → x = w := fun {x bx rx} h1 h2 => by
    rcases g6 h1 with rfl | rfl | h
    · rw [g1] at h1; cases h1; cases h2
    · rfl
    · rw [h] at h2; cases h2
  exact (key U.mem.ev hop).trans (key V.mem.ev hop').symm

/-- **A warp's place for rows is safe in its first use.** -/
theorem row_old (TN : ToldAll W) (F : Fetched W) (c o : Nat) (h1 : 1536 ≤ o) (h2 : o < 30720) : SafeOld W c o where
  data := fun {e} hold hm hl => by
    obtain ⟨wr, e0, t, i, b, U⟩ := row_use TN F hold hm hl h1 h2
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
    obtain ⟨wa, a0, t, i, ba, U⟩ := row_use TN F ha (.inr hw) hla h1 h2
    obtain ⟨wb, b0, t', i', bb, V⟩ := row_use TN F hb hm hlb h1 h2
    obtain rfl := U.writes.1.1 hw
    right
    rcases Nat.lt_trichotomy (trn W t i) (trn W t' i') with h | h | h
    · exact .inl (turn_order TN U V hne h)
    · cases wb
      · exact .inl (in_out TN U V hne h)
      · exact (hne (row_in_one TN U V h)).elim
    · exact .inr (.inl (turn_order TN V U (Ne.symm hne) h))
  cover := fun {e} ho hr hl => by
    obtain ⟨wr, e0, t, i, b, U⟩ := row_use TN F ho (.inl hr) hl h1 h2
    obtain rfl := U.writes.2.1 hr
    have h := U.how
    simp only [Bool.false_eq_true, ite_false] at h
    obtain ⟨hx, he0, -⟩ := h
    obtain ⟨q, hq, hqe⟩ := out_waited TN hx he0 U.mem.plain
    rw [U.cta] at hq
    obtain ⟨z, L⟩ := pull_rules TN U.four he0 (by omega) U.cta
    obtain ⟨a, ⟨t', i', a1, x, i0, g1, g2, g3, g4, g5, hs, hA⟩, -, -⟩ := ((L.rules.good W.ha q).wait hq).reached _ (Nat.lt_succ_self _) 1 (by change 1 < 1 + 1; decide)
    rcases pullSeat_is hs with ⟨-, h, -⟩ | ⟨hin, -, rfl, rfl⟩
    · cases h
    obtain ⟨j, y, hroot⟩ := hA.hit.root
    obtain ⟨rfl, rfl, -, q', oq, ld, r, w, u0, u1, o1, o2, o3, k1, k2, k4, k5, -⟩ := in_events TN hin hroot
    have hin_o : sm k c o ∈ ld := by
      have h3 := k5 o (by rw [g2]; exact U.low) (by rw [g2]; exact U.high)
      rwa [show t'.1.val = c from g1] at h3
    have hwl : W.H.In w (sm k c o) := (in_unit k2).2 hin_o
    have hww : W.H.Writes w := by simp [Exec.Writes, Exec.acc?, k2, Op.writes]
    have hold : Old W w := ⟨t', i', ⟨i0, _, _, hroot, .inr (by simp [Exec.issueOf, k2])⟩, by
      have tb : ∀ q < tlen, potOk (tab [(0, 5804, 0), (5804, 6483, 1), (6483, 6486, 0), (6487, 6502, 0)]) [(5803, 1)] q = true := tab_ok (by decide +kernel)
      have := (W.way t').pot tb g3.le (a := 0) (by rw [show (W.st t' i').pc = 680 from hin]; decide) (by rw [show (W.st t' i').pc = 680 from hin]; decide)
      simp only [weigh, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at this; omega⟩
    obtain ⟨wr', e0', t2, i2, b2, V⟩ := row_use TN F hold (.inr hww) hwl h1 h2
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
    obtain ⟨wr, e0, t, i, b, U⟩ := row_use TN F ho hmo hl h1 h2
    obtain ⟨-, y, he0⟩ := U.at_
    refine hne ?_
    rw [(home_sm W c o).1]
    unfold Exec.originCta; rw [U.mem.ev]; exact (cta_own he0).trans (by rw [U.cta])
  over := fun {a e t i j y} ha hm hl hc hw h5803 he htc => by
    obtain ⟨wr, e0, t2, i2, b, U⟩ := row_use TN F ha hm hl h1 h2
    exact rows_gone TN U hc hw he htc h5803
end World
end Lachesis.MegaMoeEightGpus
