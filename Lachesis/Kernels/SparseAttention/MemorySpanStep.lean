import Kernels.SparseAttention.MemorySpanTrace

/-! # Instructions which cannot mark a pipeline word -/

namespace Lachesis.SparseAttention.Memory
open Front

variable {k : KLaunch} {d : KDecoded} {H : History k d} {t : Thread k}
    {i j m n pc arg : Nat} {op : MbOp} {f : Fence} {xs : List Tree.Item}
    {pos : Nat → Nat} {r : Rec} {q : Tree} {P : Tree.Item → Prop}

def ClearAt (xs : List Tree.Item) (i : Nat) :=
  ∃ x, xs[i]? = some x ∧ Dry x.recd

theorem ClearAt.fence (site : Soft.Site xs i m (Tree.fence f .done)) : ClearAt xs i := by
  obtain ⟨x,hx,obs,_⟩ := site
  exact ⟨x,hx,.fence (by rw [obs.effect])⟩

theorem ClearAt.meet {ord : Bool} {ok : Offers → Bool} {next : Told → Pick → Tree}
    {tail : Told → Pick → List (List (Ev Loc))} {present : Told → Pick → Bool}
    {check : Told → Pick → Prop}
    (site : Soft.Site xs i m (.ask (Tree.meeting t pc arg ord ok tail present check) next) P) :
    ClearAt xs i := by
  obtain ⟨x,hx,obs,_⟩ := site
  refine ⟨x,hx,?_⟩
  have head := Tree.meetRecord_offer t m pc arg ord (ok x.told.ins) (tail x.told x.pick)
    (present x.told x.pick) x.told
  rw [← obs.effect] at head
  intro c a tag
  generalize x.recd = r at head tag
  cases tag <;> simp [Shield.waitRec,Shield.arriveRec,tileRec,Shield.askRec] at head

theorem ClearAt.excludes (clock : Bank.Clock H) (placed : Tree.Positions (H.runs t) xs pos)
    (start : pos 0 < i) (last : i < pos j) (len : j < xs.length)
    (quiet : ∀ u, 0 < u → u < j → ClearAt xs u)
    (at_ : H.AtTick t i op) : False := by
  obtain ⟨_,hr,tag,_⟩ := clock.tag at_
  induction j with
  | zero => omega
  | succ j ih =>
    rcases lt_trichotomy i (pos j) with lt|eq|gt
    · exact ih lt (by omega) (fun u lo hi => quiet u lo (by omega))
    · have nz : 0 < j := by by_contra! h; rw [show j=0 by omega] at eq;omega
      obtain ⟨_,hx,dry⟩ := quiet j nz (by omega)
      rw [eq] at hr
      cases hr.symm.trans (placed.hit hx)
      exact dry _ _ tag
    · have hit := tag.visible
      cases hr.symm.trans (placed.gap j len i gt last)
      simp [Bank.Touch] at hit

end Lachesis.SparseAttention.Memory
#print axioms Lachesis.SparseAttention.Memory.ClearAt.excludes
