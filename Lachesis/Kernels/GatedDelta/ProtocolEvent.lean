import Kernels.GatedDelta.History
import Kernels.GatedDelta.Host
import Kernels.GatedDelta.Sync
import Kernels.FA4Causal.Ring.Plan

/-! # The event of a marked record

The record index includes silent steps. A returned wait is stage one,
after a test at stage zero. An arrival may name a signal of an issued
unit instead of an event of the thread. For a tensor load the signal
is the fourth access, after descriptor, source and copy. -/

namespace Lachesis.GatedDelta.Protocol

open Front Exec.Ring

variable {k : KLaunch} {d : KDecoded} {H : History k d} {t : Thread k}
    {i j u n m p : Nat} {a b : H.E} {x : MbWord} {op : MbOp}

noncomputable def name (H : History k d) : H.E → Name (Thread k) Loc :=
  Classical.choose H.graph

theorem names (H : History k d) (a : H.E) :
    (k.prog d).evAt H.runs (name H a) = some ((H.X.ev a).mapE (name H)) :=
  (Classical.choose_spec H.graph).2.2.1 a

theorem name_inj (H : History k d) : Function.Injective (name H) :=
  (Classical.choose_spec H.graph).1

/-- Position in the unit, or none for a thread's release. -/
def signal (w : Nat) (x : MbWord) (p : Nat) : Option Nat :=
  if w = 8 ∨ w = 10 ∨ x.channel = .beta ∧ x.back = false then some 0
  else if w = 9 ∧ 0 < p then some 3 else none

def position (t : Thread k) (i : Nat) : MbOp → Name (Thread k) Loc
  | .wait .. => .own t i 1 0
  | .arrive x _ p => match signal (wp t) x p with
    | none => .own t i 0 0
    | some n => .unit t i 0 n

def Record (H : History k d) (t : Thread k) (i : Nat) (op : MbOp) : Prop :=
  ∃ r, (H.runs t)[i]? = some r ∧
    match op with
    | .wait x m =>
      ∃ u v, r.own[0]? = some [.acc ⟨mb t.1 x.off,
        .read (.strong .relaxed .cta) (.test (.parity (m % 2 == 0))) u⟩] ∧
        r.own[1]? = some [.acc ⟨mb t.1 x.off,
        .read (.strong .acquire .cta) (.wait (.parity (m % 2 == 0))) v⟩]
    | .arrive x _ p =>
      ∃ v, match signal (wp t) x p with
        | none => r.own[0]? = some [.acc ⟨mb t.1 x.off,
            .rmw (.strong (.relaxed,.release) .cta) (x.mode.upd p) (some .ret) v⟩]
        | some j => (r.unit[0]?).bind (·[j]?) = some (.signal (mb t.1 x.off) (x.mode.upd p) v)

theorem position_eq {t' : Thread k} {op' : MbOp}
    (h : position t i op = position t' j op') : t = t' ∧ i = j := by
  cases op <;> cases op' <;> simp only [position] at h
  all_goals repeat' split at h
  all_goals simp only [Name.own.injEq,Name.unit.injEq,reduceCtorEq] at h
  all_goals tauto

theorem own_at {y : Ev Loc} (h : name H a = .own t i u j)
    (hy : ownAt H.runs t i u j = some y) :
    H.X.ev a = .own t (t,i) u y := by
  have hv := names H a
  rw [h] at hv
  cases he : H.X.ev a <;> simp [Prog.evAt,hy,he,Event.mapE] at hv
  obtain ⟨rfl,rfl,rfl,rfl⟩ := hv
  rfl

theorem named_own (h : name H a = .own t i u j) :
    ∃ y, H.X.ev a = .own t (t,i) u y := by
  have hv := names H a
  rw [h,Prog.evAt] at hv
  obtain ⟨y,hy,_⟩ := Option.map_eq_some_iff.mp hv
  exact ⟨_,own_at h hy⟩

theorem position_issuer (h : name H a = position t i op) :
    ∃ b u y, H.X.ev b = .own t (t,i) u y ∧ (b = a ∨ H.X.issueOf a = some b) ∧
      (∀ x m, op = .wait x m → b = a) := by
  have direct : ∀ n, name H a = .own t i n 0 →
      ∃ b u y, H.X.ev b = .own t (t,i) u y ∧ (b = a ∨ H.X.issueOf a = some b) ∧
        (∀ x m, op = .wait x m → b = a) := by
    intro n hn
    obtain ⟨_,he⟩ := named_own hn
    exact ⟨_,_,_,he,.inl rfl,fun _ _ _ => rfl⟩
  cases op with
  | wait => exact direct 1 h
  | arrive x m p =>
    simp only [position] at h
    split at h
    · exact direct 0 h
    · have hv := names H a
      rw [h] at hv
      cases he : H.X.ev a <;>
        simp only [Prog.evAt,he,Event.mapE,Option.bind_eq_some_iff,Option.map_eq_some_iff] at hv
      all_goals obtain ⟨r,hr,b,hb,eq⟩ := hv
      all_goals simp only [Event.unit.injEq,reduceCtorEq] at eq
      obtain ⟨_,hy⟩ := named_own eq.1.symm
      exact ⟨_,_,_,hy,.inr (by simp [Exec.issueOf,he]),by simp⟩

theorem Record.wait (h : Record H t i (.wait x m)) (ha : name H a = .own t i 1 0) :
    ∃ v, H.X.ev a = .own t (t,i) 1 (.acc ⟨mb t.1 x.off,
      .read (.strong .acquire .cta) (.wait (.parity (m%2 == 0))) v⟩) := by
  obtain ⟨r,hr,_,v,_,hv⟩ := h
  exact ⟨v,own_at ha (by simp [ownAt,hr,hv])⟩

theorem Record.test (h : Record H t i (.wait x m)) (ha : name H a = .own t i 0 0) :
    ∃ v, H.X.ev a = .own t (t,i) 0 (.acc ⟨mb t.1 x.off,
      .read (.strong .relaxed .cta) (.test (.parity (m%2 == 0))) v⟩) := by
  obtain ⟨r,hr,v,_,hv,_⟩ := h
  exact ⟨v,own_at ha (by simp [ownAt,hr,hv])⟩

theorem Record.direct (h : Record H t i (.arrive x m p)) (hs : signal (wp t) x p = none)
    (ha : name H a = position t i (.arrive x m p)) :
    ∃ v, H.X.ev a = .own t (t,i) 0 (.acc ⟨mb t.1 x.off,
      .rmw (.strong (.relaxed,.release) .cta) (x.mode.upd p) (some .ret) v⟩) := by
  obtain ⟨r,hr,v,hv⟩ := h
  simp only [position,hs] at ha hv
  exact ⟨v,own_at ha (by simp [ownAt,hr,hv])⟩

theorem Record.unit (h : Record H t i (.arrive x m p)) (hs : signal (wp t) x p = some j)
    (ha : name H a = position t i (.arrive x m p)) :
    ∃ b v, H.X.ev a = .unit b (.signal (mb t.1 x.off) (x.mode.upd p) v) ∧
      name H b = .own t i 0 0 := by
  obtain ⟨r,hr,v,hv⟩ := h
  simp only [position,hs] at ha hv
  obtain ⟨b,⟨fp,y⟩,he,hb,eq⟩ := Prog.unit_ev (names H) ha hr hv
  cases y <;> simp [Access.signal,Op.mapR] at eq
  rcases eq with ⟨rfl,rfl,rfl,rfl,rfl⟩
  exact ⟨b,_,he,hb⟩

theorem Record.update (h : Record H t i (.arrive x m p))
    (ha : name H a = position t i (.arrive x m p)) : Update H.X a (x.mode.upd p) := by
  cases hs : signal (wp t) x p with
  | none =>
    obtain ⟨v,hv⟩ := h.direct hs ha
    exact ⟨.thread,.cta,some .ret,v,by simp [Exec.acc?,hv],trivial⟩
  | some j =>
    obtain ⟨_,v,hv,_⟩ := h.unit hs ha
    exact ⟨.unit,.cluster,none,v,by simp [Exec.acc?,hv,Access.signal],trivial⟩

theorem Record.prior (h : Record H t i (.wait x m)) {y : Ev Loc}
    (he : H.X.ev b = .own t (t,j) u y) (lt : i < j) :
    ∃ a, name H a = position t i (.wait x m) ∧ H.X.Before a b ∧ H.X.po a b := by
  obtain ⟨r,hr,_,v,_,hv⟩ := h
  have hy : ownAt H.runs t i 1 0 = some (.acc ⟨mb t.1 x.off,
      .read (.strong .acquire .cta) (.wait (.parity (m%2 == 0))) v⟩) := by
    simp [ownAt,hr,hv]
  obtain ⟨a,ha⟩ := H.earlier he (.inl lt) hy
  obtain ⟨_,p,hp,hn,hh⟩ := Prog.own_name (names H) ha
  simp only [Prod.mk.injEq,true_and] at hp
  subst_vars
  have zero : p = 0 := by
    cases p <;> simp [ownAt,hr,hv] at hh ⊢
  subst p
  have acq : Acquire H.X a (.parity (m%2 == 0)) := ⟨_,_,_,_,_,_,ha⟩
  have ok := acq.returns H.ok
  have po := H.po ha he (.inl lt)
  exact ⟨_,hn,.single (.inl (.inl ⟨.inl ok.blocks,po,.inl ok.acq⟩)),po⟩

end Lachesis.GatedDelta.Protocol
