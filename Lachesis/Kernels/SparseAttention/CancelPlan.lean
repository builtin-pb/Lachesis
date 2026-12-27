import Kernels.SparseAttention.CancelMarks
import Kernels.SparseAttention.CancelNames
import Kernels.FA4Causal.Ring.Induction

/-! # The full and empty barriers of the scheduler

The request contributes a 16-byte completion and a separate declaration.
All 330 readers contribute one acknowledgment apiece, including the
scheduler and the single elected matrix lane. -/

namespace Lachesis.SparseAttention.CLC
open Front Shield Exec Exec.Ring

variable {k : KLaunch} {d : KDecoded} {t u : Thread k} {H : History k d}
    {start : Thread k → Nat} {i j n p m c : Nat} {a e e' q : H.E} {b : Bool}

def mode : Bool → Mode | false => .ring 1 [16] | true => .ring 330 []

def arrival (c o tx : Nat) (v : Val) : Ev Loc :=
  .acc ⟨mb c o,.rmw (.strong (.relaxed,.release) .cta) (.mb 1 (tx : Nat)) (some .ret) v⟩

def waited (c o n : Nat) (v : Val) : Ev Loc :=
  .acc ⟨mb c o,.read (.strong .acquire .cta) (.wait (.parity (n%2 == 0))) v⟩

namespace Clock

inductive Seat (C : Clock H start) (t : Thread k) (i n : Nat) (e : H.E) : Bool → Nat → Prop
  | pledge {v} (hw : t.2.val = 296) (h : C.Hit t i n 3)
      (he : H.X.ev e = .own t (t,i) 0 (arrival t.1 229624 16 v)) :
      Seat C t i n e false 0
  | signal {x u s} (hw : t.2.val = 296) (h : C.Hit t i n 2)
      (hs : H.X.ev s = .own t (t,i) 0 (.issue (.tryCancel x)))
      (he : H.X.ev e = .unit s (.signal (mb t.1 229624) (.mb 0 (-16)) u)) :
      Seat C t i n e false 1
  | note {v} (ht : Reader t) (h : C.Hit t i n 6)
      (he : H.X.ev e = .own t (t,i) 0 (arrival t.1 229632 0 v)) :
      Seat C t i n e true (chair t)

inductive Due (C : Clock H start) (t : Thread k) (i : Nat) : Bool → Nat → Prop
  | ready {n : Nat} (hw : t.2.val = 296) (h : C.Hit t i n 0) : Due C t i true n
  | wait {n : Nat} (h : C.Hit t i n 4) : Due C t i false (n+1)

def plan (C : Clock H start) (c : Nat) : Ring.Plan Bool H.E where
  dom _ := True
  mode := mode
  arr b n p e := ∃ (t : Thread k) (i : Nat), t.1.val = c ∧ C.Seat t i n e b p
  wait b n e := ∃ (t : Thread k) (i : Nat) (v : Val), t.1.val = c ∧ C.Due t i b n ∧
    H.X.ev e = .own t (t,i) 1 (waited t.1 (offset b) n v)

variable {C : Clock H start}

theorem Seat.fp (h : C.Seat t i n e b p) : H.X.fp e = mb t.1 (offset b) := by
  cases h with
  | pledge _ _ h | note _ _ h => simp [Exec.fp,h,Ev.fp,arrival,offset]
  | signal _ _ _ h => simp [Exec.fp,h,Access.signal,offset]

theorem Seat.bound (h : C.Seat t i n e b p) : p < (mode b).slots := by
  cases h with
  | pledge => decide
  | signal => decide
  | note ht => exact chair_bound ht

theorem Seat.upd (h : C.Seat t i n e b p) : Update H.X e ((mode b).upd p) := by
  cases h with
  | pledge _ _ h => exact ⟨.thread,.cta,some .ret,_,by rw [Exec.acc?,h]; rfl,trivial⟩
  | signal _ _ _ h => exact ⟨.unit,.cluster,none,_,by rw [Exec.acc?,h]; rfl,trivial⟩
  | @note v ht _ h =>
    refine ⟨.thread,.cta,some .ret,v,?_,trivial⟩
    have : (mode true).upd (chair t) = .mb 1 ((0 : Nat) : Int) := by
      change (Mode.ring 330 []).upd _ = _
      simp only [Mode.upd,chair_bound ht, ↓reduceIte,List.sum_nil]; split <;> rfl
    rw [this, Exec.acc?,h]; rfl

theorem Seat.source (h : C.Seat t i n e b p) :
    C.Site t i ∧ ∃ a y, H.X.ev a = .own t (t,i) 0 y ∧ H.X.tcgen05 a = false ∧
      (a = e ∨ H.X.issueOf e = some a) := by
  cases h with
  | pledge _ hh he | note _ hh he =>
    exact ⟨hh.toSite,_,_,he,by simp [tcgen05,he,arrival],.inl rfl⟩
  | signal _ hh hs he =>
    exact ⟨hh.toSite,_,_,hs,by simp [tcgen05,hs,AsyncOp.tcgen05,AsyncOp.committed],
      .inr (by simp [issueOf,he])⟩

theorem Due.site (h : C.Due t i b n) : C.Site t i := by
  cases h with
  | wait h | ready _ h => exact h.toSite

theorem Seat.unique (h : C.Seat t i n e b p) (h' : C.Seat u j n e' b p)
    (hc : t.1 = u.1) : e = e' := by
  cases h with
  | pledge ht hi he =>
    cases h' with
    | pledge hu hj he' =>
      obtain rfl : t = u := Prod.ext hc (Fin.ext (ht.trans hu.symm))
      obtain rfl := hi.unique hj
      obtain ⟨r,hr,hm⟩ := hi.rec_
      cases hm
      exact one_own he he' hr ⟨_,rfl⟩
  | signal ht hi hs he =>
    cases h' with
    | signal hu hj hs' he' =>
      obtain rfl : t = u := Prod.ext hc (Fin.ext (ht.trans hu.symm))
      obtain rfl := hi.unique hj
      obtain ⟨r,hr,hm⟩ := hi.rec_
      cases hm
      obtain rfl := one_own hs hs' hr ⟨_,rfl⟩
      exact one_unit he he' hs hr rfl
  | note ht hi he =>
    generalize hch : chair t = p at h'
    cases h' with
    | note hu hj he' =>
      obtain rfl := chair_unique ht hu hc hch
      obtain rfl := hi.unique hj
      obtain ⟨r,hr,hm⟩ := hi.rec_
      cases hm
      exact one_own he he' hr ⟨_,rfl⟩

theorem Seat.index {p' : Nat} (h : C.Seat t i n e b p) (h' : C.Seat u j m e b p') :
    n = m ∧ p = p' := by
  cases h with
  | pledge _ hi he =>
    cases h' with
    | pledge _ hj he' =>
      rw [he] at he'; cases he'
      have := hi.next; have := hj.next
      exact ⟨by omega,rfl⟩
    | signal _ _ _ he' => rw [he] at he'; cases he'
  | signal _ hi hs he =>
    cases h' with
    | pledge _ _ he' => rw [he] at he'; cases he'
    | signal _ hj hs' he' =>
      rw [he] at he'
      cases (Event.unit.inj he').1
      rw [hs] at hs'; cases hs'
      have := hi.next; have := hj.next
      exact ⟨by omega,rfl⟩
  | note _ hi he =>
    cases h' with
    | note _ hj he' =>
      rw [he] at he'; cases he'
      have := hi.next; have := hj.next
      exact ⟨by omega,rfl⟩

end Clock
end Lachesis.SparseAttention.CLC
