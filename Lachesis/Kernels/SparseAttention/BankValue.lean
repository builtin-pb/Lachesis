import Kernels.SparseAttention.BankOwes

/-! # The exact amount contributed by a performed record

Completion of a skipped stripe replaces the corresponding sixteen
signals. This uses the instruction's own chosen branch. -/

namespace Lachesis.SparseAttention.Bank
open Front

variable {k : KLaunch} {d : KDecoded} {H : History k d} {t : Thread k}
  {i o n s p : Nat} {r : Rec} {e : H.E}

theorem Clock.label (C : Clock H) (h : H.AtTick t i (.arrive o n s))
    (cell : Cell o) : ∃ p, Index (flags H.runs t.1 o n) o s p :=
  required_index (C.owes h cell)

theorem Clock.pledged (C : Clock H) (h : H.AtTick t i (.arrive o n s))
    (cell : Cell o) (hs : pledge o ≠ 0 → s = 0) : s < count o := by
  by_cases eq : pledge o = 0
  · have hg : ¬gather o ∧ o ≠ 229400 ∧ o ≠ 229408 := by
      unfold pledge at eq
      unfold gather
      split_ifs at eq <;> omega
    rw [count,ite_eq_right (by omega)]
    rcases C.owes h cell with e|⟨lo,hi,_⟩
    · exact e
    · exact (hg.1 ⟨lo,hi⟩).elim
  rw [hs eq]
  exact count_pos o

theorem Origin.skip (h : Origin H.runs t.1 (some (.arrive o n s)) r)
    (hg : gather o) (hs : s > 0) :
    flags H.runs t.1 o n ((s-1)/16) = r.unit.isEmpty := by
  obtain ⟨_,_,a,eq⟩ := h _ _ _ rfl hg hs
  exact (flags_eq a _).trans eq

theorem Index.copy (h : Index (flags H.runs t.1 o n) o s p)
    (hs : s > 0) (hen : o = 229400 ∨ o = 229408 ∨ gather o)
    (live : gather o → flags H.runs t.1 o n ((s-1)/16) = false) :
    (mode (flags H.runs t.1 o n) o).upd p = .mb 0 (-(payment o : Int)) := by
  have hc : count o = 1 := by
    rcases hen with rfl|rfl|hg
    · rfl
    · rfl
    · exact (count_gather hg).1
  rw [h.paid (by omega),amount,ite_eq_right (by rintro ⟨hg,hf⟩; rw [live hg] at hf; contradiction)]

theorem Index.skipped (h : Index (flags H.runs t.1 o n) o s p)
    (hs : s > 0) (hg : gather o)
    (skip : flags H.runs t.1 o n ((s-1)/16) = true) :
    (mode (flags H.runs t.1 o n) o).upd p = .mb 0 (-8192) := by
  have hc := (count_gather hg).1
  rw [h.paid (by omega),amount,ite_eq_left ⟨hg,skip⟩]
  rfl

theorem Index.committed (h : Index (flags H.runs t.1 o n) o 0 p)
    (box : 229416 ≤ o ∧ o < 229488) :
    (mode (flags H.runs t.1 o n) o).upd p = .mb 1 0 := by
  rw [h.announced (count_pos o),show pledge o = 0 by unfold pledge; split_ifs <;> omega]
  rfl

end Lachesis.SparseAttention.Bank
