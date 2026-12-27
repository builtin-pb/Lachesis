import Kernels.SparseAttention.BankAnswer
import Kernels.SparseAttention.BankPaid
import Kernels.SparseAttention.BankMissing
import Kernels.SparseAttention.Hang

/-! # The pending parity read of a stalled lane -/

namespace Lachesis.SparseAttention.Stall
open Front Exec Progress

variable {k : KLaunch} {d : KDecoded} {S : Stall k d} {t : Thread k}
  {b : S.E} {i p o n : Nat} {a : Access Loc Empty .thread} {x y : Val}

structure Pending (S : Stall k d) (t : Thread k) (i o n : Nat) (x y : Val) (b : S.E) : Prop where
  waits : S.G.WaitsAt S.D b
  site : S.H.AtTick t i (.wait o n)
  rec_ : (S.runs t)[i]? = some (Shield.waitRec t.1 o n x y)
  ev : S.G.ev b = .own t (t,i) 1 (CLC.waited t.1 o n y)
  test : ∃ a, S.H.X.ev a = .own t (t,i) 0 (CLC.tested t.1 o n x)

theorem Waiting.pending (w : Waiting S t i p a b) (h : S.H.AtTick t i (.wait o n)) :
    ∃ x y, Pending S t i o n x y b := by
  obtain ⟨_,hr,tag,_⟩ := (Bank.clock S.H).tag h
  cases tag with
  | @wait _ _ x y _ =>
    obtain ⟨j,hj⟩ := w.own
    change (S.runs t)[i]? = some _ at hr
    rw [own_at hr] at hj
    have hb := w.blocks
    rcases p with _|_|p <;> rcases j with _|j <;> simp [Shield.waitRec] at hj
    · subst a; cases hb
    subst a
    refine ⟨x,y,w.waits,h,hr,w.event,?_⟩
    exact w.before (n := 0) (.inr ⟨rfl,by decide⟩) (by rw [own_at hr]; rfl)

theorem Pending.absent (w : Pending S t i o n x y b)
    {e : S.H.E} {v : Ev Loc} (ev : S.H.X.ev e = .own t (t,i) 1 v) : False := by
  obtain ⟨name,inj,_,hn,_⟩ := id S.ex.upTo
  have go {u : S.E} {z : Ev Loc} (h : S.G.ev u = .own t (t,i) 1 z) :
      name u = .own t i 1 0 := by
    obtain ⟨j,m,eq,hj,hy⟩ := Prog.own_name hn h
    obtain rfl := (Prod.mk.inj eq).2
    rw [own_at w.rec_] at hy
    cases m with
    | zero => exact hj
    | succ => simp [Shield.waitRec] at hy
  exact w.waits.1 (inj ((go (S.sub.own_iff.mp ev)).trans (go w.ev).symm) ▸ e.2)

theorem Pending.missing (w : Pending S t i o n x y b) {a : Bank.Address}
    (eq : a.val = o) : ¬(Bank.plan S.H t.1).Filled a n := by
  subst o
  intro h
  have C := Bank.clock S.H
  obtain ⟨e,arr⟩ := h 0 (Ring2.Mode.valid_slots ((C.rules t.1).valid a n))
  obtain ⟨j,q,_,site,he,_⟩ := C.after w.site arr
  obtain rfl := C.at_unique w.site site a.2.1
  exact w.absent he

end Lachesis.SparseAttention.Stall
