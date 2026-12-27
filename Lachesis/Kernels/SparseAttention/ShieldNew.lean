import Kernels.SparseAttention.ShieldGiven

/-! # The value at the start of a live interval -/

namespace Lachesis.SparseAttention.Shield
open Front Flow

variable {k : KLaunch} {d : KDecoded} {t : Thread k} {s z : State} {r : Rec}
  {e : Row}

theorem Step.num (h : Setup k d) (hn : Step (env k d t) t s r z)
    (hk : Known s.pc t.2.val s.regs) (hz : (zone s.pc).has t.2.val = true)
    (hne : e.base ≠ e.r) (hc : numSet s.pc e (line s.pc) = true) :
    z.regs e.r = e.eval t.2.val (slotOf z.regs e.base) := by
  have set {y : Nat} (hs : z = (s.set e.r y).adv)
      (hy : e.eval (bif e.byLane then t.2.val else 0) (slotOf s.regs e.base) = some y) :
      z.regs e.r = e.eval t.2.val (slotOf z.regs e.base) := by
    rw [e.project] at hy
    have hb : slotOf z.regs e.base = slotOf s.regs e.base := by
      rw [hs]
      simp [slotOf, TState.adv, hne]
    rw [hb, hy, hs]
    simp [TState.adv]
  unfold numSet at hc
  split at hc
  · rename_i hl
    simp only [Bool.and_eq_true,nbeq] at hc
    obtain ⟨⟨rfl, ha⟩, hc⟩ := hc
    obtain ⟨ns, hs, hy⟩ := opt_any (allAt_value hz hc s.regs)
    simp only [Bool.and_eq_true, Option.isNone_iff_eq_none, beq_iff_eq] at hy
    exact set (hn.alu h hl (hk.args h hs) ha hy.1) hy.2
  · rename_i hl
    simp only [Bool.and_eq_true,nbeq] at hc
    obtain ⟨rfl, hc⟩ := hc
    have hv := allAt_value hz hc s.regs
    rw [Bool.and_eq_true, beq_iff_eq] at hv
    obtain ⟨y, hs, hy⟩ := opt_any hv.2
    simp only [Bool.and_eq_true, Nat.blt_eq, beq_iff_eq] at hy
    exact set (hn.mapa h hl (hk.src h hs) (hk.src h hv.1) hy.1) hy.2
  · simp only [Bool.and_eq_true,nbeq] at hc
    obtain ⟨⟨⟨⟨hp,ha⟩,hb⟩,_⟩,hc⟩ := hc
    have hy := allAt_value hz hc s.regs
    rw [hb, ha, hn.2 hp]
    exact (beq_iff_eq.mp hy).symm

theorem Step.given (h : Setup k d) (hn : Step (env k d t) t s r z)
    (hk : Known s.pc t.2.val s.regs) (hz : (zone s.pc).has t.2.val = true)
    (hp : 126 ≤ s.pc) (he : e ∈ rows) (ha : e.a = s.pc+1) :
    e.Holds t.2.val z.regs := by
  have hg := List.all_eq_true.1 rows_given e he
  rw [rowGiven, Bool.or_eq_true, nbeq, ha, Nat.add_sub_cancel] at hg
  rcases hg with hg | hg
  · omega
  unfold Row.Holds
  unfold givenAt at hg
  cases ht : e.tag <;> rw [ht] at hg
  case counter => exact hn.counter h hk hg
  case scale =>
    simp only [Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, nbeq] at hg
    exact hn.scale h hk hg.1 hg.2
  case stage =>
    simp only [Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, nbeq] at hg
    have hv : e.v = .stage := by
      unfold Row.tag at ht
      generalize e.v = u at ht ⊢
      cases u <;> first | rfl | cases ht
    rw [Row.eval, Row.base, hv]
    exact hn.stage h hk hg.1 hg.2
  case num =>
    simp only [Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, nbeq] at hg
    exact hn.num h hk hz hg.1 hg.2

theorem Row.Holds.frame {x : Nat} (hh : e.Holds x s.regs) (hr : z.regs e.r = s.regs e.r)
    (hb : z.regs e.base = s.regs e.base) : e.Holds x z.regs := by
  unfold Holds at hh ⊢
  cases ht : e.tag <;> rw [ht] at hh
  case scale b j =>
    have he : e.base = b := by
      unfold Row.tag at ht
      unfold Row.base
      generalize e.v = u at ht ⊢
      cases u <;> cases ht
      rfl
    rw [he] at hb
    simpa only [hr,hb] using hh
  all_goals simpa only [slotOf,hr,hb] using hh

end Lachesis.SparseAttention.Shield
