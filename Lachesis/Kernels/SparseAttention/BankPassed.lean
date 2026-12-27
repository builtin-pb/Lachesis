import Kernels.SparseAttention.BankPrev
import Kernels.SparseAttention.BankOne
import Kernels.SparseAttention.BankProgram
import Kernels.SparseAttention.HangProgram

/-! # From the phase indices to earlier performed events -/

namespace Lachesis.SparseAttention.Bank
open Front Progress Exec

variable {k : KLaunch} {d : KDecoded} {H : History k d} {t u : Thread k} {z : Job}
  {i j p n m s o : Nat} {c : Fin k.nctas} {w : Address} {e a q : H.E}

theorem clock (H : History k d) : Clock H :=
  ⟨fun t => Checks.program H.setup (H.setup.tasks_jobs H.issued.2.2 t.1),program H⟩

theorem Seat.unique {s' : Nat} (C : Clock H) (cell : Cell o)
    (h : Seat H t i o m p a s) (g : Seat H u j o m p e s') (hc : t.1 = u.1) : a = e := by
  have same := g.index
  rw [← hc] at same
  obtain rfl := h.index.raw same
  obtain ⟨rfl,rfl⟩ := C.by_seat h.site g.site cell hc
  exact h.pay.one C h.site cell g.pay (by simp) (by simp)

theorem Clock.acquired (C : Clock H) (h : H.AtTick t i (.wait o n)) (here : H.Here t i) :
    ∃ q v, H.X.ev q = .own t (t,i) 1 (CLC.waited t.1 o n v) := by
  obtain ⟨_,hr,tag,_⟩ := C.tag h
  cases tag with
  | @wait _ _ _ v =>
    obtain ⟨a,ha⟩ := here i le_rfl (p := 1) (q := 0)
      (z := CLC.waited t.1 o n v) (by rw [own_at hr]; rfl)
    exact ⟨a,v,ha⟩

theorem Clock.floor (C : Clock H) (h : (plan H c).wait w (n+2) q) :
    ∃ r, (plan H c).wait w (n+1) r ∧ H.X.po r q := by
  obtain ⟨t,i,v,hc,site,hq⟩ := h
  obtain ⟨_,r⟩ := C.ranked site w.2.1
  obtain ⟨z,hz,loc⟩ := r.when_
  obtain ⟨y,hy,m,lt,mem⟩ := Pulse.previous hz loc w.2.1 (by omega)
  obtain ⟨j,le,hj⟩ := C.behind site r hy mem w.2.1 lt
  obtain ⟨b,x,hb⟩ := C.acquired hj (H.past_of hq j le)
  exact ⟨b,⟨t,j,x,hc,hj,hb⟩,H.po hb hq (.inl le)⟩

def Returned (H : History k d) (e : H.E) (t : Thread k) (o p : Nat) : Prop :=
  ∃ i q v, H.AtTick t i (.wait o p) ∧
    H.X.ev q = .own t (t,i) 1 (CLC.waited t.1 o p v) ∧ H.X.Before q e

def Passed (H : History k d) (e : H.E) (t : Thread k) (n : Nat) : Prop :=
  ∀ ⦃z m o p⦄, z ∈ work k H.runs t.1 → Pulse t z (wait m o p) →
    m < n → o < 229624 → Returned H e t o p

theorem Seat.passed (C : Clock H) (h : Seat H t i o m p a s)
    (r : Rank H t i n (.arrive o m s)) (le : a = e ∨ H.X.Before a e) :
    Passed H e t n := by
  intro y l b phase hy w lt high
  have low : 229400 ≤ b := by cases w <;> omega
  obtain ⟨j,hj,site⟩ := C.behind h.site r hy w ⟨low,high⟩ lt
  obtain ⟨q,v,hq⟩ := C.acquired site (h.pay.past j hj)
  refine ⟨j,q,v,site,hq,?_⟩
  have before {x : H.E} {y : Ev Loc} (he : H.X.ev x = .own t (t,i) 0 y) : H.X.Before q x :=
    .single (.inl (.inl ⟨.inl (by simp [blocks,Exec.acc?,hq,CLC.waited,Op.blocks]),
      H.po hq he (.inl hj),.inl (by simp [acq,Exec.acc?,hq,CLC.waited,Op.acq])⟩))
  have ha : H.X.Before q a := by
    cases h.pay with
    | own he _ => exact before he
    | signal hi he =>
      exact (before hi).trans (.single (.inl (.inr (.inl (by simp [issueOf,he])))))
  rcases le with rfl|le
  · exact ha
  · exact ha.trans le

end Lachesis.SparseAttention.Bank
