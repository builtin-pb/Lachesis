import Kernels.SparseAttention.MaskConsumer
import Kernels.SparseAttention.MemoryReceipt
import Kernels.SparseAttention.BankPassed

/-! # Recovering the tile of a mask access from its last barrier -/
namespace Lachesis.SparseAttention.MaskRole
open Front Memory Progress Exec
variable {k : KLaunch} {d : KDecoded} {H : History k d} {t s : Thread k}
    {i j p n m o z b c : Nat} {A B : Access Loc Empty .thread} {y w : Job}
    {x e : H.E} {a : MbOp} {u v : Cursor}

theorem position (clock : Bank.Clock H) (watch : Watch t (Tree.program t (tasks k H.runs t.1)))
    (hz : Bank.Mask z) (he : H.X.ev e = .own t (t,i) 0 (.acc A))
    (hit : H.X.In e (sm c z))
    (op : (∃ v, A.op = .read .weak .ret v) ∨ wp t = 9 ∧ ∃ n, A.op = .write .weak n) :
    ∃ s, Prior H t i s ∧ Mark t z s.mark ∧ ∀ a, ¬H.AtTick t i a := by
  obtain ⟨_,_,idx,own⟩ := H.own he
  cases idx
  obtain ⟨r,hr,hm⟩ := Option.bind_eq_some_iff.mp own
  obtain ⟨st,hs,hx⟩ := Option.bind_eq_some_iff.mp hm
  have mem : sm c z ∈ A.fp := by simpa [Exec.In,Exec.fp,he,Ev.fp] using hit
  obtain ⟨s,pr,eq⟩ := mark clock watch (H.past_of he) hr hz
    ⟨st,hs,A,List.mem_of_getElem? hx,⟨c,mem⟩,op⟩
  refine ⟨s,pr,eq,?_⟩
  intro a ha
  obtain ⟨r',hr',tag,_⟩ := clock.tag ha
  obtain rfl := Option.some.inj (hr.symm.trans hr')
  exact tag.at_word (.inl ⟨st,List.mem_of_getElem? hs,A,List.mem_of_getElem? hx,mem⟩) (.inr hz)

private theorem wait_position (h : Pulse t y (Progress.wait n o p)) (lo : 229600 ≤ o) (hi : o < 229624) :
    ∃ j < tiles k y.r, o = 229600+8*((y.I+j)%3) ∧ p = (y.I+j)/3 := by
  cases h <;> first | omega | exact ⟨_,by assumption,rfl,rfl⟩

private theorem give_position (h : Pulse t y (give n o p b)) (eq : o = 229544) :
    ∃ j < tiles k y.r, p = y.I+j := by
  cases h <;> first | omega | exact ⟨_,by assumption,rfl⟩

private theorem mask_cell (hz : Bank.Mask z) :
    Bank.Cell (229600+8*((z-229376)/8)) ∧ 229600 ≤ 229600+8*((z-229376)/8) := by
  unfold Bank.Mask at hz
  unfold Bank.Cell
  omega

private theorem waited (clock : Bank.Clock H) (cell : Bank.Cell o) (low : 229600 ≤ o)
    (pr : Prior H t i u) (eq : u.mark = some (.wait o p)) :
    ∃ y ∈ work k H.runs t.1, ∃ j < tiles k y.r,
      u.mark = some (.wait (229600+8*((y.I+j)%3)) ((y.I+j)/3)) ∧ o = 229600+8*((y.I+j)%3) := by
  obtain ⟨_,_,site,_⟩ := pr _ eq
  obtain ⟨_,rank⟩ := clock.ranked site cell
  obtain ⟨y,hy,w⟩ := rank.when_
  obtain ⟨j,hj,slot,phase⟩ := wait_position w low cell.2
  exact ⟨y,hy,j,hj,eq.trans (congrArg₂ (fun o p => some (MbOp.wait o p)) slot phase),slot⟩

theorem store_position (clock : Bank.Clock H) (hz : Bank.Mask z)
    (hw : wp t = 9) (pr : Prior H t i u) (eq : Mark t z u.mark) :
    ∃ y ∈ work k H.runs t.1, ∃ j < tiles k y.r,
      u.mark = some (.wait (229600+8*((y.I+j)%3)) ((y.I+j)/3)) ∧
      (y.I+j)%3 = (z-229376)/8 := by
  rw [Mark,ite_eq_right (by omega)] at eq
  obtain ⟨p,eq⟩ := eq
  obtain ⟨y,hy,j,hj,site,slot⟩ := waited clock (mask_cell hz).1 (mask_cell hz).2 pr eq
  exact ⟨y,hy,j,hj,site,by omega⟩

theorem load_position (clock : Bank.Clock H)
    (hw : wp t < 4) (pr : Prior H t i u) (eq : Mark t z u.mark) :
    ∃ y ∈ work k H.runs t.1, ∃ j < tiles k y.r,
      u.mark = some (.arrive 229544 (y.I+j) t.2) ∧ (y.I+j)%3 = (z-229376)/8 := by
  rw [Mark,ite_eq_left hw] at eq
  obtain ⟨p,eq,slot⟩ := eq
  obtain ⟨_,_,site,_⟩ := pr _ eq
  obtain ⟨_,rank⟩ := clock.ranked site (show Bank.Cell 229544 from ⟨by decide,by decide⟩)
  obtain ⟨y,hy,w⟩ := rank.when_
  obtain ⟨j,hj,rfl⟩ := give_position w rfl
  exact ⟨y,hy,j,hj,eq,slot⟩

end Lachesis.SparseAttention.MaskRole
