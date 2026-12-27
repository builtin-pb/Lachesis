import Kernels.SparseAttention.RotaryCopies

/-! # Eight scalar slot loads per rotary lane

The first four addresses subtract a displacement modulo 2^64. The
cursor itself names piece four. The last three add a displacement.
Only the first tile of each row also waits for the Q consumer. -/

namespace Lachesis.SparseAttention
open Front Flow Rotary

variable {k : KLaunch} {d : KDecoded} {th : Thread k}
  {pc n m r p i t l g : Nat} {b : Regs} {q : Tree}

private theorem tableAddress (h : Setup k d) (hr : r < rows k) (ht : t < tiles k r)
    (hl : l < 64) (hg : g < 8) :
    Rotary.index t l g < 2048 ∧ Arr.ids.addr k + 4*(2048*r + Rotary.index t l g) < 2^64 := by
  have hi : Rotary.index t l g < 2048 := h.index_lt hr ht (by omega)
  have ha := h.area .ids
  simp only [Arr.size] at ha
  exact ⟨hi, by omega⟩

private theorem shift (h : Setup k d) (hr : r < rows k) (ht : t < tiles k r)
    (hl : l < 64) (g : Nat) (hg : g < 8) :
    AluOp.apply (.add 64) [cursor k r l t,(2^64 - 128 + 32*g)%2^64] =
      Arr.ids.addr k + 4*(2048*r + Rotary.index t l g) := by
  have ha := (tableAddress h hr ht hl hg).2
  rw [a_add]
  unfold cursor
  unfold Rotary.index at ha ⊢
  omega

namespace Walk

private theorem loadSlot (h : Setup k d) {x y : Nat}
    (hr : r < rows k) (ht : t < tiles k r) (hl : l < 64) (g : Nat) (hg : g < 8)
    (hp : Nat.blt pc Site.length = true)
    (hc : line pc = (none,.ldNc 4 [x] (.disp y 64 0)))
    (ha : b.lookup y = some (Arr.ids.addr k + 4*(2048*r + Rotary.index t l g)))
    (cont : Walk (env k d th) n (pc+1) m ((x,slot k r (Rotary.index t l g))::b) q) :
    Walk (env k d th) (n+1) pc m b (Tree.slots k r (Rotary.index t l g) 1 q) := by
  obtain ⟨hi,hu⟩ := tableAddress h hr ht hl hg
  refine slots h hr hi (Nat.mod_one _) (.inl rfl) hp hc ?_ cont
  rw [opd,ha]
  change some (ofInt 64 ((_ : Nat) + (0 : Int))) = _
  rw [Int.add_zero, ofInt_nat hu]

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option pp.maxSteps 300

theorem rotaryTile (h : Setup k d)
    (hr : r < rows k) (ht : t < tiles k r) (hl : l < 64) (hi : i+t < 2^32)
    (cont : Walk (env k d th) n 3188 m (loop k l r p i t) q) :
    Walk (env k d th) (n+104) 3084 m (loop k l r p i t)
      (Tree.rotaryTile k th.1 r l p i t q) := by
  have T := h.ofText th
  have move := shift h hr ht hl
  have ready := rotaryCopies h hl cont
  have mismatch : Phase.odd .parity (1-(i+t)%2) = ((i+t)%2 == 0) := by
    rcases Nat.mod_two_eq_zero_or_one (i+t) with he|he <;> rw [he] <;> rfl
  refine Go.alu T rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu T rfl rfl rfl rfl rfl (move 0 (by decide)) ?_
  refine loadSlot h hr ht hl 0 (by decide) rfl rfl rfl ?_
  refine Go.alu T rfl rfl rfl rfl rfl (move 1 (by decide)) ?_
  refine loadSlot h hr ht hl 1 (by decide) rfl rfl rfl ?_
  refine Go.alu T rfl rfl rfl rfl rfl (move 2 (by decide)) ?_
  refine loadSlot h hr ht hl 2 (by decide) rfl rfl rfl ?_
  refine Go.alu T rfl rfl rfl rfl rfl (move 3 (by decide)) ?_
  refine loadSlot h hr ht hl 3 (by decide) rfl rfl rfl ?_
  refine loadSlot h hr ht hl 4 (by decide) rfl rfl rfl ?_
  refine Go.alu T rfl rfl rfl rfl rfl (move 5 (by decide)) ?_
  refine loadSlot h hr ht hl 5 (by decide) rfl rfl rfl ?_
  refine Go.alu T rfl rfl rfl rfl rfl (move 6 (by decide)) ?_
  refine loadSlot h hr ht hl 6 (by decide) rfl rfl rfl ?_
  refine Go.alu T rfl rfl rfl rfl rfl (move 7 (by decide)) ?_
  refine loadSlot h hr ht hl 7 (by decide) rfl rfl rfl ?_
  refine Go.alu T rfl rfl rfl rfl rfl (previous hi) ?_
  iterate 3 refine Go.alu T rfl rfl rfl rfl rfl rfl ?_
  refine wait h rfl rfl rfl rfl rfl (by decide) mismatch ?_
  refine Go.alu T rfl rfl rfl rfl rfl (a_ne _ _) ?_
  by_cases hz : t = 0
  · rw [ite_eq_left hz]
    refine Go.past T rfl rfl rfl (ind_zero (by omega)) ?_
    iterate 3 refine Go.alu T rfl rfl rfl rfl rfl rfl ?_
    refine wait h rfl rfl rfl rfl rfl (by decide) (response_phase p) ?_
    refine Go.sel ?_ ready
    repeat' first | exact True.intro | refine And.intro rfl ?_
  · rw [ite_eq_right hz]
    refine Go.taken T rfl rfl rfl (ind_ne.mpr (by omega)) ?_
    refine Go.sel ?_ (Go.mono ready (by omega))
    repeat' first | exact True.intro | refine And.intro rfl ?_

end Walk
end Lachesis.SparseAttention
