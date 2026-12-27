import Kernels.SparseAttention.MemorySpanRead

/-! # A skipped rescale has no Tensor Memory store

The segment includes a pair of proxy fences and exactly four shared
probability stores. A competing rescale in the same lane would have
to occur between these same two phase marks. -/

namespace Lachesis.SparseAttention.Memory
open Front Progress

variable {k : KLaunch} {d : KDecoded} {H : History k d} {t : Thread k}
    {i j m n a r p I z : Nat} {e : H.E} {f : Nat → Nat}
    {xs : List Tree.Item} {pos : Nat → Nat}

private theorem quiet (before : pos 0 < i) (after : i < pos n)
    (placed : Tree.Positions (H.runs t) xs pos) (len : n < xs.length)
    (no : ∀ u, 0 < u → u < n → ∃ x, xs[u]? = some x ∧ Cursor.isIssue x.recd = false)
    (hit : ∃ r, (H.runs t)[i]? = some r ∧ Cursor.isIssue r = true) : False := by
  obtain ⟨_,hr,yes⟩ := hit
  induction n with
  | zero => omega
  | succ n ih =>
    rcases lt_trichotomy i (pos n) with lt|eq|gt
    · exact ih lt (by omega) (fun u lo hi => no u lo (by omega))
    · have nz : 0 < n := by by_contra! h;rw [show n=0 by omega] at eq;omega
      obtain ⟨_,hx,empty⟩ := no n nz (by omega)
      rw [eq] at hr
      cases hr.symm.trans (placed.hit hx)
      cases yes.symm.trans empty
    · cases hr.symm.trans (placed.gap n len i gt after)
      cases yes

theorem no_scale (clock : Bank.Clock H) (hw : wp t < 4)
    (vis : Visit k t.1 0 0 (tasks k H.runs t.1) r p I) (hj : j < tiles k r) (nz : 0 < j)
    (placed : Tree.Positions (H.runs t) xs pos) (stamp : Tree.Stamped (H.AtTick t) xs pos)
    (sites : Soft.Handoff t (I+j) j a false f m xs)
    {s : Cursor} {w q L l : Nat} (hl : l < tiles k w) (role : LaneAt t w L l z s true)
    (h : Use H t.1 t.2 z e t i w q L s (io true) (input true) true)
    (eq : L+l = I+j-1) : False := by
  have old := Mma.tagged stamp (sites.previous (by omega)) rfl
  have next := Mma.tagged stamp sites.arrive rfl
  have mark := role.mark
  rw [eq] at mark
  obtain ⟨_,lt,prior,_⟩ := h.prior _ mark
  have lo : pos 0 < i :=
    clock.at_unique old prior (by simp only [Bank.Cell,MbOp.offset];omega) ▸ lt
  have le := (role.atTime hw h.visit hl).until clock h.prior next
    (by simp only [Bank.Cell,MbOp.offset];omega) (on_route vis) (.pFull hw hj)
    (by simp only [Job.receive,time];split <;> omega)
  have hi : i < pos (Soft.oldPV j+6+Soft.scaleLength j false) := by
    apply lt_of_le_of_ne le
    intro equal
    obtain ⟨_,hr,one⟩ := h.one
    obtain ⟨_,_,hs,obs,_⟩ := sites.arrive.record placed
    rw [← equal,obs.effect] at hs
    cases hr.symm.trans hs
    cases one
  refine quiet lo hi placed (by rw [sites.length]; omega) ?_ h.issue
  intro u low high
  have first := sites.before
  have last := sites.after
  have pub := sites.publish
  simp [Soft.oldPV,Soft.scaleLength,Nat.ne_of_gt nz] at high first last pub
  by_cases front : u = 1
  · subst u
    obtain ⟨_,hx,obs,_⟩ := first
    exact ⟨_,hx,by rw [obs.effect];rfl⟩
  by_cases back : u = 6
  · subst u
    obtain ⟨_,hx,obs,_⟩ := last
    exact ⟨_,hx,by rw [obs.effect];rfl⟩
  obtain ⟨_,hx,obs,_⟩ := pub (u-2) (by omega)
  rw [show 2+(u-2)=u by omega] at hx
  exact ⟨_,hx,by rw [obs.effect];rfl⟩

end Lachesis.SparseAttention.Memory
#print axioms Lachesis.SparseAttention.Memory.no_scale
