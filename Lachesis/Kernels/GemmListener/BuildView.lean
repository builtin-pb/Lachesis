import Kernels.GemmListener.BuildMeet
import Kernels.GemmListener.BuildFoot
import Kernels.GemmListener.BuildLists
import Proofs.Kit.Warp.Answer

/-! # An execution, whole or as far as it is done, and each thread's way along a list

`View` holds the runs of all threads with their states, and an admitted execution of them as far as it goes; `Track` the ways that the runs take along lists made from any answers `a`, a thread each its own. One argument serves for both.
-/

namespace Lachesis.GemmListener
open Front Flow

variable {k : KLaunch} {d : KDecoded} {runs : Thread k → List Rec} {st : Thread k → Nat → State} {E : Type} {H : Exec (ids (Thread k) Nat Nat Loc) E}

/-- Every event of the runs is there. -/
def All (runs : Thread k → List Rec) (H : Exec (ids (Thread k) Nat Nat Loc) E) : Prop := ∀ {t : Thread k} {i j n : Nat} {z : Ev Loc}, ownAt runs t i j n = some z → ∃ e, H.ev e = .own t (t, i) j z
/-- Thread `t` has come to its `i`-th record. -/
def Nears (runs : Thread k → List Rec) (H : Exec (ids (Thread k) Nat Nat Loc) E) (t : Thread k) (i : Nat) : Prop := (∃ (e : E) (i' j : Nat) (y : Ev Loc), i ≤ i' ∧ H.ev e = .own t (t, i') j y) ∨ All runs H

theorem Nears.le {t : Thread k} {i i' : Nat} (h : Nears runs H t i) (hi : i' ≤ i) : Nears runs H t i' := h.imp_left fun ⟨e, i1, j, y, h1, h2⟩ => ⟨e, i1, j, y, hi.trans h1, h2⟩
theorem Nears.of {t : Thread k} {i j : Nat} {e : E} {y : Ev Loc} (h : H.ev e = .own t (t, i) j y) : Nears runs H t i := .inl ⟨e, i, j, y, le_rfl, h⟩

structure View (k : KLaunch) (d : KDecoded) (runs : Thread k → List Rec) (st : Thread k → Nat → State) {E : Type} (H : Exec (ids (Thread k) Nat Nat Loc) E) : Prop where
  set : Setup k d
  start : ∀ t, st t 0 = (env k d t).start
  run : ∀ t, Along k d t (runs t) (st t)
  met : (k.prog d).Met runs
  sched : (k.prog d).Scheduled runs
  he : (k.prog d).ExecutesUpTo runs H
  ha : H.Admitted
  /-- What a thread issues before an event of its own is there, and what stands beside it, unless it waits. -/
  back : ∀ {e : E} {t : Thread k} {i j : Nat} {y : Ev Loc}, H.ev e = .own t (t, i) j y → ∀ {i' j' n : Nat} {z : Ev Loc}, i' < i ∨ i' = i ∧ j' < j → ownAt runs t i' j' n = some z → ∃ e', H.ev e' = .own t (t, i') j' z
  beside : ∀ {e : E} {t : Thread k} {i j : Nat} {y : Ev Loc}, H.ev e = .own t (t, i) j y → ∀ {n : Nat} {z : Ev Loc}, ownAt runs t i j n = some z → (∀ b, z = .acc b → b.op.blocks = false) → ∃ e', H.ev e' = .own t (t, i) j z
  units : ∀ {i0 : E} {t : Thread k} {i u n : Nat} {r : Rec} {y : Ev Loc} {b : Access Loc Nat .unit}, H.ev i0 = .own t (t, i) 0 y → (runs t)[i]? = some r → (r.own[0]?).bind (·[u]?) = some y → (r.unit[u]?).bind (·[n]?) = some b →
    ∃ (e i1 : E) (b' : Access Loc E .unit), H.ev e = .unit i1 b' ∧ H.ev i1 = .own t (t, i) 0 y ∧ ∃ name : E → Name (Thread k) Loc, (⟨b'.fp, b'.op.mapR name⟩ : Access Loc _ .unit) = ⟨b.fp, b.op.mapR (.unit t i u)⟩
  all : (∀ e t r j, H.ev e ≠ .own t r j .fail) ∨ All runs H

theorem issues_along {t : Thread k} : ∀ {rs : List Rec} {st : Nat → State}, Along k d t rs st → Issues (env k d t) (st 0) rs (st rs.length)
  | [], _, _ => rfl
  | r :: rs, st, h => ⟨st 1, h 0 r rfl, issues_along (rs := rs) (st := fun i => st (i + 1)) fun i r' hr => h (i + 1) r' (by simpa using hr)⟩

namespace View
variable (V : View k d runs st H) {t u : Thread k} {i j n m : Nat} {r : Rec} {e : E}
include V

theorem later (t : Thread k) : Prog.Later (env k d t) (env k d t).start (runs t) := ⟨_, V.start t ▸ issues_along (V.run t)⟩

/-- **What is read of the parameter is what the host gave.** -/
theorem heard (hq : Quiet k d r) (h : ∀ {n : Nat} {y : Ev Loc}, (r.own[0]?).bind (·[n]?) = some y → ∃ e, H.ev e = .own t (t, i) 0 y) : Heard k d r := by
  intro st hst fp v hm hf a hi
  obtain ⟨-, h0 | ⟨st', h0, -⟩⟩ := hq
  · rw [h0] at hst; cases hst
  rw [h0] at hst; obtain rfl := List.mem_singleton.1 hst
  obtain ⟨n, hn⟩ := List.mem_iff_getElem?.1 hm
  obtain ⟨e, he⟩ := h (n := n) (y := .acc ⟨fp, .read .weak .ret v⟩) (by simp [h0, hn])
  refine load_of_inits V.he V.ha he hi fun w l hrf => ?_
  obtain ⟨hw, -, h1, h2⟩ := V.ha.wf.rf_wf _ _ _ hrf
  obtain ⟨j, rfl⟩ := hf l (by simpa [Exec.In, Exec.fp, he, Ev.fp] using h2)
  exact V.set.param_init V.later V.he hw h1

/-- All events of a record are there that a thread has gone past. -/
theorem there {i' : Nat} (hf : Nears runs H t i) (hi : i' < i) (hr : (runs t)[i']? = some r) {y : Ev Loc} (hy : (r.own[j]?).bind (·[n]?) = some y) : ∃ e, H.ev e = .own t (t, i') j y := by
  have ho : ownAt runs t i' j n = some y := by simp [ownAt, hr, hy]
  rcases hf with ⟨e, i1, j1, y1, h1, h2⟩ | h
  · exact V.back h2 (.inl (by omega)) ho
  · exact h ho
end View

/-! ## The ways along the lists -/

abbrev plan (a : Thread k → Nat → Nat) (N : Thread k → Nat) (t : Thread k) : List Entry := acts k t.1 (wp t) (ln t) (el t) (a t) (N t)

/-- How far each thread is on its list: `P` along it, `Q` behind a stop. -/
structure Track (k : KLaunch) (d : KDecoded) (runs : Thread k → List Rec) (st : Thread k → Nat → State) (a : Thread k → Nat → Nat) (N : Thread k → Nat) where
  P : Thread k → List Rec
  Q : Thread k → List Rec
  ts : Thread k → List Tag
  F : Thread k → List Entry
  m : Thread k → Nat
  eq : ∀ t, runs t = P t ++ Q t
  path : ∀ t, Path k d t (a t) 0 {} (plan a N t) (P t) (ts t) (m t) (toldAt {} (ts t) (P t).length) (F t)
  ends : ∀ t, (Q t = [] ∧ ((∃ r y, Valid (env k d t) (st t (P t).length) r y) ∨ Frail k (a t) (toldAt {} (ts t) (P t).length) (F t) ∨ F t = [] ∧ Exited (env k d t) (st t (P t).length))) ∨
    ∃ r post, Q t = r :: post ∧ Stop k d t (a t) (m t) (toldAt {} (ts t) (P t).length) (st t ((P t).length + 1)) (F t) r
  visits : ∀ t, Visits (a t) (N t)

/-- How many records a thread makes at most, if it makes `V` squares. -/
noncomputable def bound (h : Setup k d) (V : Nat) : Nat := Finset.univ.sup fun t : Thread k => (follows (t := t) h V).choose

theorem View.track (V : View k d runs st H) {a : Thread k → Nat → Nat} {N : Thread k → Nat} (hv : ∀ t, Visits (a t) (N t)) : ∃ T : Track k d runs st a N, ∀ t, (T.P t).length ≤ bound V.set (N t) := by
  have key (t : Thread k) : ∃ P Q ts F m, runs t = P ++ Q ∧ P.length ≤ bound V.set (N t) ∧ Path k d t (a t) 0 {} (plan a N t) P ts m (toldAt {} ts P.length) F ∧
      ((Q = [] ∧ ((∃ r y, Valid (env k d t) (st t P.length) r y) ∨ Frail k (a t) (toldAt {} ts P.length) F ∨ F = [] ∧ Exited (env k d t) (st t P.length))) ∨
        ∃ r post, Q = r :: post ∧ Stop k d t (a t) m (toldAt {} ts P.length) (st t (P.length + 1)) F r) := by
    have hs := (follows (t := t) V.set (N t)).choose_spec _ (hv t)
    generalize hn : (follows (t := t) V.set (N t)).choose = n at hs
    rw [← V.start t] at hs
    obtain ⟨P, Q, ts, m, q, F, h1, h2, h3, -, h5⟩ := hs.follow (V.run t)
    subst hn
    obtain rfl := h3.facts.2.1.symm
    refine ⟨P, Q, ts, F, m, h1, h2.trans ?_, ?_, h5⟩
    · exact Finset.le_sup (f := fun u : Thread k => (follows (t := u) V.set (N t)).choose) (Finset.mem_univ t)
    · rwa [show (st t 0).meets = 0 by rw [V.start t]; rfl] at h3
  choose P Q ts F m h1 h2 h3 h4 using key
  exact ⟨⟨P, Q, ts, F, m, h1, h3, h4, hv⟩, h2⟩
end Lachesis.GemmListener
