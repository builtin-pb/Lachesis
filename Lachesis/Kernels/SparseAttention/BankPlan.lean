import Kernels.SparseAttention.BankRequired
import Kernels.SparseAttention.BankStamp
import Kernels.SparseAttention.CancelContact

/-! # Labelling the performed arrival and wait events

The contribution of an asynchronous copy is its signal. The record
position belongs to the issuing thread in both cases. The position
for a wait is the second event of waitLoop. -/

namespace Lachesis.SparseAttention.Bank
open Front Exec Exec.Ring2

variable {k : KLaunch} {d : KDecoded} {t u : Thread k} {H : History k d}
    {i j m n o p s : Nat} {a e q : H.E} {c : Fin k.nctas} {op : Upd}

abbrev Address := {o : Nat // Cell o ∧ o%8 = 0}

inductive Pays (H : History k d) (t : Thread k) (i o : Nat) (e : H.E) : Upd → Prop
  | own {scope ord u ret v}
      (he : H.X.ev e = .own t (t,i) 0 (.acc ⟨mb t.1 o,
        .rmw (.strong (.relaxed,ord) scope) u ret v⟩))
      (ok : match ret with | some (.wait _) => False | _ => True) :
      Pays H t i o e u
  | signal {x op u v} (hi : H.X.ev x = .own t (t,i) 0 (.issue op))
      (he : H.X.ev e = .unit x (.signal (mb t.1 o) u v)) : Pays H t i o e u

structure Seat (H : History k d) (t : Thread k) (i o m p : Nat) (a : H.E) (s : Nat) : Prop where
  site : H.AtTick t i (.arrive o m s)
  index : Index (flags H.runs t.1 o m) o s p
  pay : Pays H t i o a ((mode (flags H.runs t.1 o m) o).upd p)

noncomputable def plan (H : History k d) (c : Fin k.nctas) : Ring2.Plan Address H.E where
  mode o m := mode (flags H.runs c o m) o
  arr o m p a := ∃ t : Thread k, ∃ i s, t.1 = c ∧ Seat H t i o m p a s
  wait o n q := ∃ t : Thread k, ∃ i v, t.1 = c ∧ H.AtTick t i (.wait o n) ∧
    H.X.ev q = .own t (t,i) 1 (CLC.waited t.1 o n v)

theorem Pays.fp (h : Pays H t i o e op) : H.X.fp e = mb t.1 o := by
  cases h with
  | own he _ => simp [Exec.fp,he,Ev.fp]
  | signal _ he => simp [Exec.fp,he,Access.signal]

theorem Pays.update (h : Pays H t i o e op) : Ring2.Update H.X e op := by
  cases h with
  | @own sc ord _ ret v he hok =>
    refine ⟨.thread,ord,sc,ret,v,by rw [Exec.acc?,he];rfl,?_⟩
    cases ret with
    | none => trivial
    | some b => cases b <;> first | trivial | exact hok
  | signal _ he =>
    exact ⟨.unit,.release,.cluster,none,_,by rw [Exec.acc?,he];rfl,trivial⟩

theorem Pays.past (h : Pays H t i o e op) : H.Past t i := by
  cases h with
  | own he _ | signal he _ => exact H.past_of he

theorem Pays.names {op' : Upd} (h : Pays H t i o e op) (g : Pays H u j o e op') :
    t = u ∧ i = j := by
  cases h with
  | own he _ =>
    cases g with
    | own hg _ => injection he.symm.trans hg with h1 h2 _ _;exact ⟨h1,(Prod.mk.inj h2).2⟩
    | signal _ hg => cases he.symm.trans hg
  | signal hi he =>
    cases g with
    | own hg _ => cases he.symm.trans hg
    | signal hj hg =>
      injection he.symm.trans hg with hx _
      subst_vars
      injection hi.symm.trans hj with h1 h2 _ _
      exact ⟨h1,(Prod.mk.inj h2).2⟩

theorem Seat.same {q s' : Nat} (C : Clock H) (cell : Cell o)
    (h : Seat H t i o m p e s) (g : Seat H u j o n q e s') :
    m = n ∧ p = q := by
  obtain ⟨rfl,rfl⟩ := h.pay.names g.pay
  cases C.same h.site g.site cell cell
  exact ⟨rfl,h.index.unique g.index⟩

theorem plan_valid (H : History k d) (c : Fin k.nctas) (w : Address) (m : Nat) :
    ((plan H c).mode w m).Valid := valid w.2.1

theorem plan_next (H : History k d) (c : Fin k.nctas) (w : Address) (m : Nat) :
    ((plan H c).mode w m).state (m+1) ∅ =
    ((plan H c).mode w (m+1)).state (m+1) ∅ := by
  simp only [plan,empty]

end Lachesis.SparseAttention.Bank
