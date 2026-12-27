import Kernels.SparseAttention.SoftBytes
import Kernels.SparseAttention.Named

/-! # One store to a peer slot between successive turns

A permission is spent by a weak store to the slot. Only a barrier
on that slot's word can replenish it. The invariant runs on local
trees and survives the insertion of silent records. -/

namespace Lachesis.SparseAttention.Soft
open Front Named

variable {k : KLaunch} {s t : Thread k} {r : Rec} {i j : Nat} {l : Loc}

inductive Slot
  | score (i : Nat)
  | scalar (base : Nat)

def Slot.bar (t : Thread k) : Slot → Bar
  | .score _ => .all
  | .scalar _ => sync (wp t)

inductive Slot.Fits (t : Thread k) : Slot → Loc → Prop
  | score {i u : Nat} (hi : i < 8) (hu : u < 16) :
      Fits t (.score i) (sm t.1 (exchange (peer (wp t)) (ln t) i+u))
  | scalar {b u : Nat} (hb : b = 229664 ∨ b = 230176) (hu : u < 4) :
      Fits t (.scalar b) (sm t.1 (b+4*t.2.val+u))

theorem Slot.Fits.unique {a b : Slot} (hs : wp s < 4) (ht : wp t < 4)
    (left : Fits s a l) (right : Fits t b l) : s = t ∧ a = b := by
  generalize eq : l = y at right
  cases left with
  | score hi hu =>
    cases right with
    | score hj hv =>
      have h := exchange_owner hs ht hi hj hu hv eq
      exact ⟨h.1,congrArg _ h.2.1⟩
    | scalar hb hv =>
      have := (Loc.byte.inj eq).2.2
      have := exchange_range hs hi hu
      have := scalar_range ht hb hv
      omega
  | scalar ha hu =>
    cases right with
    | score hj hv =>
      have := (Loc.byte.inj eq).2.2
      have := scalar_range hs ha hu
      have := exchange_range ht hj hv
      omega
    | scalar hb hv =>
      have h := scalar_owner hs ht ha hb hu hv eq
      exact ⟨h.1,congrArg _ h.2.1⟩

def Wrote (r : Rec) (l : Loc) : Prop :=
  ∃ xs ys v, r.own[0]? = some xs ∧ Ev.acc ⟨ys,.write .weak v⟩ ∈ xs ∧ l ∈ ys

abbrev Permit := Slot → Prop

structure Shift (t : Thread k) (p q : Permit) (r : Rec) : Prop where
  write : ∀ c o, PeerByte o → Wrote r (sm c o) → ∃ a, a.Fits t (sm c o) ∧ p a ∧ ¬q a
  reset : ∀ a, q a → p a ∨ ∃ u v, Mark t.1 (a.bar t) r u v

theorem Shift.idle {p : Permit} (h : ∀ c o, PeerByte o → ¬Wrote r (sm c o)) :
    Shift t p p r := ⟨fun c o hp hw => (h c o hp hw).elim,fun _ g => .inl g⟩

inductive Checks (t : Thread k) : Permit → Tree → Prop
  | done {p : Permit} : Checks t p .done
  | step {p q : Permit} {a : Action} {next : Told → Pick → Tree}
      (rule : ∀ m u v r, a.effect m u v r → r.fails = false → Shift t p q r)
      (tail : ∀ u v, Checks t q (next u v)) : Checks t p (.ask a next)

def Serial (t : Thread k) (rs : List Rec) : Prop :=
  ∃ f : Nat → Permit, ∀ i r, rs[i]? = some r → Shift t (f i) (f (i+1)) r

private theorem Checks.changes {e : Env Nat Loc} {m n : Nat} {tree last : Tree}
    {rs : List Rec} {ts : List (Option Tree.Item)} {p : Permit}
    (check : Checks t p tree) (path : (Tree.plan e).Path m tree rs ts n last) :
    ∃ f : Nat → Permit, f 0 = p ∧ ∀ i r, rs[i]? = some r → Shift t (f i) (f (i+1)) r := by
  induction path generalizing p with
  | nil => exact ⟨fun _ => p,rfl,by simp⟩
  | skip h _ _ => cases h
  | @does m tree r tg f next rs ts n last h _ ih =>
    have move : ∃ q, Shift t p q r ∧ Checks t q next := by
      cases tg with
      | none =>
        obtain ⟨rfl,rfl,rfl⟩ := h
        exact ⟨p,.idle (by rintro _ _ _ ⟨_,_,_,eq,_⟩; cases eq),check⟩
      | some x =>
        obtain ⟨a,child,rfl,⟨_,_,rfl,eff⟩,good,rfl,rfl⟩ := h
        cases check with
        | step rule tail => exact ⟨_,rule _ _ _ _ eff good.1,tail _ _⟩
    obtain ⟨q,step,tail⟩ := move
    obtain ⟨z,eq,part⟩ := ih tail
    refine ⟨fun i => Nat.casesOn i p z,rfl,?_⟩
    rintro (_|i) y hit
    · have e : r = y := Option.some.inj hit
      subst y
      change Shift t p (z 0) r
      rwa [eq]
    · exact part i y hit

theorem Checks.serial {e : Env Nat Loc} {m n : Nat} {tree last : Tree}
    {rs : List Rec} {ts : List (Option Tree.Item)} {p : Permit}
    (check : Checks t p tree) (path : (Tree.plan e).Path m tree rs ts n last) : Serial t rs := by
  obtain ⟨z,_,h⟩ := check.changes path
  exact ⟨z,h⟩

theorem Serial.separated {rs : List Rec} {x y : Rec} {c o : Nat} {a : Slot}
    (h : Serial t rs) (ht : wp t < 4) (ho : PeerByte o) (fit : a.Fits t (sm c o))
    (hx : rs[i]? = some x) (wx : Wrote x (sm c o))
    (hy : rs[j]? = some y) (wy : Wrote y (sm c o)) (lt : i < j) :
    turn rs t.1 (a.bar t) (i+1) < turn rs t.1 (a.bar t) j := by
  obtain ⟨f,st⟩ := h
  obtain ⟨_,fa,_,first⟩ := (st _ _ hx).write _ _ ho wx
  obtain ⟨_,fb,last,-⟩ := (st _ _ hy).write _ _ ho wy
  obtain rfl := (fit.unique ht ht fa).2
  obtain rfl := (fit.unique ht ht fb).2
  have bound := (List.getElem?_eq_some_iff.mp hy).1
  clear hy wy
  induction j,lt using Nat.le_induction with
  | base => exact (first last).elim
  | succ j le ih =>
    have atj := List.getElem?_eq_getElem (l := rs) (i := j) (by omega)
    rcases (st _ _ atj).reset a last with ready | ⟨_,_,mark⟩
    · exact (ih ready (by omega)).trans_le (turn_mono (Nat.le_succ j))
    · rw [turn_succ atj mark]
      exact Nat.lt_succ_of_le (turn_mono le)

end Lachesis.SparseAttention.Soft
#print axioms Lachesis.SparseAttention.Soft.Serial.separated
