import Kernels.GemmListener.Order
import Kernels.GemmListener.Sim

/-! # An execution whose threads have all been told the same

`World` holds a run of every thread and an execution of it, whole or as far as it is done in a stall, together with what all that follows rests on: each thread's records are those of one list for its role, `prog`, made from the answers that its cluster shares. (`Told.lean` and what stands on it makes a `World` of any admitted execution.)
-/

namespace Lachesis.GemmListener
open Front

variable {k : KLaunch} {d : KDecoded}

/-- Thread `t` does entry `x`: it is for all lanes, or `t` is the one elected. -/
def Does (t : Thread k) (x : Entry) : Prop := x.lead = true → ln t = el t

structure World (k : KLaunch) (d : KDecoded) (E : Type) where
  /-- What each thread issues, and the execution. -/
  runs : Thread k → List Rec
  H : Exec (ids (Thread k) Nat Nat Loc) E
  /-- The answers told in the cluster whose first block is `L`, and how many squares they give it. -/
  ans : Nat → Nat → Nat
  sq : Nat → Nat
  /-- Which entry of its list a thread's `i`-th record is, if it is one's; and what the thread had been told before it. -/
  tag : Thread k → Nat → Option Entry
  told : Thread k → Nat → St
  set : Setup k d
  he : (k.prog d).ExecutesUpTo runs H
  ha : H.Admitted
  /-- What a thread issues before an event of its own is there; and so are the units of an issue. -/
  back : ∀ {e : E} {t : Thread k} {i j : Nat} {y : Ev Loc}, H.ev e = .own t (t, i) j y → ∀ {i' j' n : Nat} {z : Ev Loc}, i' < i ∨ i' = i ∧ j' < j → ownAt runs t i' j' n = some z → ∃ e', H.ev e' = .own t (t, i') j' z
  units : ∀ {i0 : E} {t : Thread k} {i u n : Nat} {r : Rec} {y : Ev Loc} {b : Access Loc Nat .unit}, H.ev i0 = .own t (t, i) 0 y → (runs t)[i]? = some r → (r.own[0]?).bind (·[u]?) = some y → (r.unit[u]?).bind (·[n]?) = some b →
    ∃ (e i1 : E) (b' : Access Loc E .unit), H.ev e = .unit i1 b' ∧ H.ev i1 = .own t (t, i) 0 y ∧ ∃ name : E → Name (Thread k) Loc, (⟨b'.fp, b'.op.mapR name⟩ : Access Loc _ .unit) = ⟨b.fp, b.op.mapR (.unit t i u)⟩
  visits : ∀ L, Visits (ans L) (sq L)

namespace World
variable {E : Type} (W : World k d E)

/-- The cluster of a thread, by its first block. -/
def clu (t : Thread k) : Nat := bl k t.1 0

/-- All that thread `t` does. -/
def prog (t : Thread k) : List Entry := acts k t.1 (wp t) (ln t) (el t) (W.ans (clu t)) (W.sq (clu t))

/-- Event `e` is in stage `j` of thread `t`'s `i`-th record, which is entry `x`'s. -/
structure Do (t : Thread k) (i : Nat) (x : Entry) (j : Nat) (y : Ev Loc) (e : E) : Prop where
  tag : W.tag t i = some x
  ev : W.H.ev e = .own t (t, i) j y

/-- Thread `t`'s `i`-th record is `r`, made as entry `x` of its list says. -/
structure Rcd (t : Thread k) (i : Nat) (x : Entry) (r : Rec) : Prop where
  tag : W.tag t i = some x
  rec_ : (W.runs t)[i]? = some r
  did : ∃ m, Did k d t.1 (wp t) (ln t) x.i x.m x.act (W.told t i) r m (W.told t (i + 1))
  ptr : (W.told t i).ptr = 0

/-- A record that is over: it does not fail, and all its events are there. -/
structure Over (t : Thread k) (i : Nat) (x : Entry) (r : Rec) : Prop extends W.Rcd t i x r where
  fine : r.fails = false
  all : ∀ {j n : Nat} {y : Ev Loc}, (r.own[j]?).bind (·[n]?) = some y → ∃ e, W.H.ev e = .own t (t, i) j y

end World

/-- **All that happens is on the lists.** -/
structure World.Right {E : Type} (W : World k d E) : Prop where
  /-- Every event of a thread's own is in a record of its list, in one that no other thread minds, or an arrival at a meeting that is not over, whose record may be of any kind, but has no units. -/
  own : ∀ {e : E} {t : Thread k} {r : Thread k × Nat} {j : Nat} {y : Ev Loc}, W.H.ev e = .own t r j y → ∃ (i : Nat) (rc : Rec) (n : Nat), r = (t, i) ∧ (W.runs t)[i]? = some rc ∧ (rc.own[j]?).bind (·[n]?) = some y ∧ ((W.tag t i = none ∧ Quiet k d rc) ∨ (∃ x, W.Rcd t i x rc) ∨
    ∃ x, W.tag t i = some x ∧ x.act.isMeet = true ∧ rc.unit = [] ∧ ((∃ o ins, y = .meet (.meet t.1 (wp t) full x.m) o ins) ∨ ∃ s v, y = .acc ⟨[.meet t.1 (wp t) full x.m], .rmw s .rendezvousArrive none v⟩))
  /-- Only what a thread issues has a unit. -/
  issue : ∀ {e i0 : E} {b : Access Loc E .unit}, W.H.ev e = .unit i0 b → ∃ (t : Thread k) (i : Nat) (a : AsyncOp), W.H.ev i0 = .own t (t, i) 0 (.issue a)
  /-- Every answer that gives another square was asked for. -/
  asked : ∀ {L v : Nat}, v + 1 < W.sq L → ∃ (t : Thread k) (i : Nat) (x : Entry) (n : Nat) (e : E), World.clu t = L ∧ W.Do t i x 0 (.issue (.tryCancel n)) e ∧ x.v = v + 1
  /-- An entry is on the thread's list, and one that it does. -/
  mem : ∀ {t : Thread k} {i : Nat} {x : Entry} {j : Nat} {y : Ev Loc} {e : E}, W.Do t i x j y e → x ∈ W.prog t ∧ Does t x
  /-- Whatever stands before it on the list, and is the thread's to do, is over. -/
  past : ∀ {t : Thread k} {i : Nat} {x x' : Entry} {j : Nat} {y : Ev Loc} {e : E}, W.Do t i x j y e → x' ∈ W.prog t → Does t x' → x'.lt x → ∃ (i' : Nat) (r : Rec), i' < i ∧ W.Over t i' x' r
  /-- And whichever record before it is an entry's is over, so nothing else was told in between. -/
  done : ∀ {t : Thread k} {i i' : Nat} {x x' : Entry} {j : Nat} {y : Ev Loc} {e : E}, W.Do t i x j y e → i' < i → W.tag t i' = some x' → ∃ r, W.Over t i' x' r
  /-- Records stand as the list has them. -/
  order : ∀ {t : Thread k} {i i' : Nat} {x x' : Entry} {j j' : Nat} {y y' : Ev Loc} {e e' : E}, W.Do t i x j y e → W.Do t i' x' j' y' e' → (i < i' ↔ x.lt x')
  /-- Nothing fails. -/
  fine : ∀ {e : E} {t : Thread k} {r : Thread k × Nat} {j : Nat}, W.H.ev e ≠ .own t r j .fail
  /-- What a thread is told stays until a record of its list changes it; in the beginning it is nothing. -/
  start : ∀ t, W.told t 0 = {}
  stay : ∀ {t : Thread k} {i : Nat}, W.tag t i = none → W.told t (i + 1) = W.told t i
  /-- An answer loaded is the cluster's, and so is a request. -/
  answer : ∀ {t : Thread k} {i : Nat} {x : Entry} {j s v : Nat} {fp : Fp} {u : Val} {e : E}, W.Do t i x j (.acc ⟨fp, .read .weak .ret u⟩) e → x.act = .answer s v → ∃ n, u = .num n ∧ n % 2 ^ 128 = W.ans (World.clu t) v
  /-- What is asked for may be asked for, once; and a cluster that is cancelled does nothing. -/
  sched : (k.prog d).Scheduled W.runs
  /-- A square that a thread comes to is one of the grid's. -/
  real : ∀ {t : Thread k} {i : Nat} {x : Entry} {j v : Nat} {y : Ev Loc} {e : E}, W.Do t i x j y e → x.v = v + 1 → v < W.sq (World.clu t) → Real k (W.ans (World.clu t)) v
  request : ∀ {t : Thread k} {i : Nat} {x : Entry} {j n v : Nat} {e : E}, W.Do t i x j (.issue (.tryCancel n)) e → x.v = v + 1 → n = W.ans (World.clu t) v
  /-- **Who comes back from a warp's meeting has heard every lane's arrival**, in order where the meeting orders memory. -/
  hear : ∀ {t : Thread k} {i : Nat} {x : Entry} {j m : Nat} {s : Strength Rd} {v : Val} {b : E}, W.Do t i x j (.acc ⟨[.meet t.1 (wp t) full m], .read s (.wait (.reached 32)) v⟩) b →
    ∀ u : Thread k, u.1 = t.1 → wp u = wp t → ∃ (i' j' : Nat) (s' : Strength (Rd × Wr)) (v' : Val) (a : E), W.Do u i' x j' (.acc ⟨[.meet t.1 (wp t) full m], .rmw s' .rendezvousArrive none v'⟩) a ∧ W.H.Before a b ∧ (x.act.ord = true → W.H.Sync a b)
  /-- **Who comes back from the cluster's barrier has heard every thread's arrival there**, in order. -/
  heard : ∀ {t : Thread k} {i : Nat} {x : Entry} {j : Nat} {s : Strength Rd} {v : Val} {b : E}, W.Do t i x j (.acc ⟨[.cround (World.clu t) 0], .read s (.wait (.reached 1024)) v⟩) b →
    ∀ u : Thread k, World.clu u = World.clu t → ∃ (i' : Nat) (x' : Entry) (j' : Nat) (s' : Strength (Rd × Wr)) (v' : Val) (a : E), W.Do u i' x' j' (.acc ⟨[.cround (World.clu t) 0], .rmw s' .rendezvousArrive none v'⟩) a ∧ W.H.Before a b ∧ W.H.Obs a b

theorem World.Right.issued {E : Type} {W : World k d E} (R : W.Right) {e i0 : E} {b : Access Loc E .unit} (h : W.H.ev e = .unit i0 b) : ∃ t r j c, W.H.ev i0 = .own t r j (.issue c) := by
  obtain ⟨t, i, a, h⟩ := R.issue h; exact ⟨t, _, _, a, h⟩

/-- The cluster of `t` was not cancelled: something was done there. -/
def World.Live {E : Type} (W : World k d E) (t : Thread k) : Prop := ∃ (u : Thread k) (e : E) (r : Thread k × Nat) (j : Nat) (y : Ev Loc), World.clu u = World.clu t ∧ W.H.ev e = .own u r j y

/-- The end: every thread of a cluster that was not cancelled has done all of its list, and left. -/
structure World.Done {E : Type} (W : World k d E) : Prop where
  whole : (k.prog d).Executes W.runs W.H
  all : ∀ t, W.Live t → ∀ x ∈ W.prog t, Does t x → ∃ (i : Nat) (r : Rec), W.Over t i x r
  exit : ∀ t, W.Live t → ∃ (e : E) (i : Nat), W.H.ev e = .own t (t, i) 0 .exit ∧ ∀ {e' : E} {i' j : Nat} {y : Ev Loc}, W.H.ev e' = .own t (t, i') j y → e' = e ∨ i' < i

/-- A stall: `W`'s execution is what is done, `D`, of the execution `G`; each thread waits, or is at its end. -/
structure World.Stall {E : Type} {D : E → Prop} (W : World k d {e // D e}) (G : Exec (ids (Thread k) Nat Nat Loc) E) : Prop where
  whole : (k.prog d).Executes W.runs G
  hang : G.HangAt D
  part : G.RestrictsTo D W.H
  /-- What a thread waits at is in an entry of its list, and all before that is over. A meeting's record may be of any kind as long as the thread waits there; it has arrived. -/
  wait : ∀ {b : E}, G.WaitsAt D b → ∃ (t : Thread k) (i : Nat) (x : Entry) (r : Rec) (j n : Nat) (a : Access Loc Empty .thread), G.ev b = .own t (t, i) j (.acc a) ∧ W.tag t i = some x ∧ (W.runs t)[i]? = some r ∧ (W.Rcd t i x r ∨ x.act.isMeet = true ∧ (∃ s v, a = ⟨[.meet t.1 (wp t) full x.m], .read s (.wait (.reached 32)) v⟩) ∧
      ∃ e j' s v, W.H.ev e = .own t (t, i) j' (.acc ⟨[.meet t.1 (wp t) full x.m], .rmw s .rendezvousArrive none v⟩)) ∧ (r.own[j]?).bind (·[n]?) = some (.acc a) ∧ x ∈ W.prog t ∧ Does t x ∧
    (∀ {j' n' : Nat} {y : Ev Loc}, j' < j → (r.own[j']?).bind (·[n']?) = some y → ∃ e, W.H.ev e = .own t (t, i) j' y) ∧ ∀ x' ∈ W.prog t, Does t x' → x'.lt x → ∃ (i' : Nat) (r' : Rec), i' < i ∧ W.Over t i' x' r'
  rest : ∀ t, W.Live t → (∃ b r j a, G.WaitsAt D b ∧ G.ev b = .own t r j (.acc a)) ∨ ∀ x ∈ W.prog t, Does t x → ∃ (i : Nat) (r : Rec), W.Over t i x r
  some_ : ∃ b, G.WaitsAt D b

end Lachesis.GemmListener
