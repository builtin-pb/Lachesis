import Kernels.MegaMoe.Site
import Kernels.MegaMoe.Ring.Window

/-!
# Events by their places in the records

An event of a world is one of its record's (`World.own_pos`, `World.unit_pos`), and at one place there is one event. `Hit` says that an event updates a barrier word, and from which record. -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec

variable {k : KLaunch} {d : KDecoded} {C : Call}

/-- A barrier word's bytes. -/
def mb (c o : Nat) : List Loc := (List.range 8).map fun j => sm c (o + j)

theorem mem_mb {c o c' o' : Nat} : sm c' o' ∈ mb c o ↔ c' = c ∧ o ≤ o' ∧ o' < o + 8 := by
  simp only [mb, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨j, h, e⟩; obtain ⟨rfl, rfl⟩ := sm_inj e; exact ⟨rfl, by omega, by omega⟩
  · rintro ⟨rfl, h1, h2⟩; exact ⟨o' - o, by omega, by rw [show o + (o' - o) = o' by omega]⟩

theorem mb_inj {c o c' o' : Nat} (h : mb c o = mb c' o') : c = c' ∧ o = o' := by
  have h1 : sm c o ∈ mb c' o' := h ▸ mem_mb.2 ⟨rfl, le_rfl, by omega⟩
  have h2 : sm c' o' ∈ mb c o := h ▸ mem_mb.2 ⟨rfl, le_rfl, by omega⟩
  obtain ⟨h3, h4, -⟩ := mem_mb.1 h1
  obtain ⟨-, h5, -⟩ := mem_mb.1 h2
  exact ⟨h3, by omega⟩

variable (W : World k d C)
namespace World

theorem named : ∃ name : W.E → Name (Thread k) Loc, Function.Injective name ∧ ∀ e, (k.prog d).evAt W.runs (name e) = some ((W.H.ev e).mapE name) := by
  obtain ⟨name, h1, -, h2, -⟩ := W.he; exact ⟨name, h1, h2⟩

variable {W}

theorem own_pos {e : W.E} {t : Thread k} {r : Thread k × Nat} {j : Nat} {x : Ev Loc} (h : W.H.ev e = .own t r j x) : ∃ (i n : Nat) (rc : Rec), r = (t, i) ∧ (W.runs t)[i]? = some rc ∧ (rc.own[j]?).bind (·[n]?) = some x := by
  obtain ⟨name, -, h2⟩ := W.named
  obtain ⟨i, n, h3, -, h4⟩ := Prog.own_name h2 h
  have h5 := h4
  simp only [ownAt, Option.bind_eq_bind, Option.bind_eq_some_iff] at h5
  obtain ⟨rc, h5, -⟩ := h5
  exact ⟨i, n, rc, h3, h5, (own_of h5).1 h4⟩

/-- A record with an event other than a failure is a step's. -/
theorem valid_of_ev {t : Thread k} {i j : Nat} {rc : Rec} {e : W.E} {x : Ev Loc} (h : W.H.ev e = .own t (t, i) j x) (hx : x ≠ .fail) (hr : (W.runs t)[i]? = some rc) : Valid (env k d t) (W.st t i) rc (W.st t (i + 1)) := by
  obtain ⟨i', n, rc', h1, h2, h3⟩ := own_pos h
  cases h1
  obtain rfl := Option.some.inj (hr.symm.trans h2)
  have N := W.nx hr
  rcases N.next with hv | hf
  · exact hv
  · exfalso
    rw [(N.fails rfl hf).1] at h3
    rcases j with _ | j
    · rcases n with _ | n <;> simp at h3
      exact hx h3.symm
    · simp at h3

/-- A stage of one event has one event. -/
theorem own_one {e e' : W.E} {t : Thread k} {i j : Nat} {x x' y : Ev Loc} {rc : Rec} (hr : (W.runs t)[i]? = some rc) (h1 : rc.own[j]? = some [y]) (h : W.H.ev e = .own t (t, i) j x) (h' : W.H.ev e' = .own t (t, i) j x') : e = e' := by
  obtain ⟨name, hi, h2⟩ := W.named
  obtain ⟨a, n, h3, h4, h5⟩ := Prog.own_name h2 h
  obtain ⟨a', n', h3', h4', h5'⟩ := Prog.own_name h2 h'
  cases h3; cases h3'
  have key : ∀ {n x}, ownAt W.runs t i j n = some x → n = 0 := fun {n x} h => by
    rw [own_of hr, h1] at h
    cases n with
    | zero => rfl
    | succ n => simp at h
  rw [key h5] at h4; rw [key h5'] at h4'
  exact hi (h4.trans h4'.symm)

/-- An asynchronous event: its record, its unit and its place there. -/
theorem unit_pos {e i0 : W.E} {b : Access Loc W.E .unit} (h : W.H.ev e = .unit i0 b) : ∃ (t : Thread k) (n u j : Nat) (rc : Rec) (b0 : Access Loc Nat .unit) (x : Ev Loc), (W.runs t)[n]? = some rc ∧ (rc.unit[u]?).bind (·[j]?) = some b0 ∧ W.H.ev i0 = .own t (t, n) 0 x ∧ (rc.own[0]?).bind (·[u]?) = some x ∧ b.fp = b0.fp ∧
    (∀ s q v, b0.op = .rmw s q none v → b.op = .rmw s q none v) ∧ (∀ s q w v, b.op = .rmw s q w v → b0.op = .rmw s q w v) ∧ (b.op.writes = b0.op.writes) ∧ (∀ s o v, b0.op = .read s o v ↔ b.op = .read s o v) ∧ (∀ s v, b0.op = .write s v ↔ b.op = .write s v) := by
  obtain ⟨name, hi, h2⟩ := W.named
  obtain ⟨t, n, u, j, rc, b0, h3, h4, h5, h6, h7⟩ := Prog.unit_name h2 h
  have h8 := h2 i0
  rw [h6] at h8
  simp only [Prog.evAt, Option.map_eq_some_iff] at h8
  obtain ⟨x, h9, h10⟩ := h8
  refine ⟨t, n, u, j, rc, b0, x, h4, h5, ?_, (own_of h4).1 h9, ?_⟩
  · cases h11 : W.H.ev i0 with
    | own t' r' j' x' => rw [h11] at h10; simp only [Event.mapE] at h10; injection h10 with a1 a2 a3 a4; subst a1 a2 a3 a4; rfl
    | init => rw [h11] at h10; cases h10
    | unit => rw [h11] at h10; cases h10
  · injection h7 with h7 h8
    refine ⟨h7, ?_⟩
    rcases b with ⟨fp, op⟩; rcases b0 with ⟨fp0, op0⟩
    simp only at h8 ⊢
    cases op <;> cases op0 <;> simp [Op.mapR, Op.writes] at h8 ⊢ <;> simp_all
/-- One place in a unit has one event. -/
theorem unit_one {e e' i0 i1 : W.E} {b b' : Access Loc W.E .unit} {t : Thread k} {n : Nat} {x x' : Ev Loc} (h : W.H.ev e = .unit i0 b) (h' : W.H.ev e' = .unit i1 b') (h0 : W.H.ev i0 = .own t (t, n) 0 x) (h1 : W.H.ev i1 = .own t (t, n) 0 x') {rc : Rec} (hr : (W.runs t)[n]? = some rc)
    (key : ∀ {u j u' j' : Nat} {a a' : Access Loc Nat .unit}, (rc.unit[u]?).bind (·[j]?) = some a → (rc.unit[u']?).bind (·[j']?) = some a' → a.fp = b.fp → a'.fp = b'.fp → a.op.writes = b.op.writes → a'.op.writes = b'.op.writes → u = u' ∧ j = j') : e = e' := by
  obtain ⟨name, hi, h2⟩ := W.named
  obtain ⟨t1, n1, u, j, rc1, b0, h3, h4, h5, h6, h7⟩ := Prog.unit_name h2 h
  obtain ⟨t2, n2, u', j', rc2, b0', h3', h4', h5', h6', h7'⟩ := Prog.unit_name h2 h'
  have nm : ∀ {i : W.E} {x : Ev Loc} {t' : Thread k} {m u : Nat}, W.H.ev i = .own t (t, n) 0 x → name i = .own t' m 0 u → t' = t ∧ m = n := fun {i x t' m u} h9 h10 => by
    obtain ⟨a, c, h11, h12, -⟩ := Prog.own_name h2 h9
    rw [h12] at h10; cases h10; cases h11; exact ⟨rfl, rfl⟩
  obtain ⟨rfl, rfl⟩ := nm h0 h6
  obtain ⟨rfl, rfl⟩ := nm h1 h6'
  obtain rfl := Option.some.inj (hr.symm.trans h4)
  obtain rfl := Option.some.inj (hr.symm.trans h4')
  have wr : ∀ {b : Access Loc W.E .unit} {b0 : Access Loc Nat .unit} {f : Nat → Name (Thread k) Loc}, (⟨b.fp, b.op.mapR name⟩ : Access Loc _ .unit) = ⟨b0.fp, b0.op.mapR f⟩ → b0.fp = b.fp ∧ b0.op.writes = b.op.writes := fun {b b0 f} h => by
    injection h with h8 h9
    refine ⟨h8.symm, ?_⟩
    rcases b with ⟨fp, op⟩; rcases b0 with ⟨fp0, op0⟩
    simp only at h9 ⊢
    cases op <;> cases op0 <;> simp [Op.mapR, Op.writes] at h9 ⊢
  obtain ⟨rfl, rfl⟩ := key h5 h5' (wr h7).1 (wr h7').1 (wr h7).2 (wr h7').2
  exact hi (h3.trans h3'.symm)

/-- **Event `a` updates the word at place `o` of block `c`** by `u`: an arrival of record `i` of thread `t` itself, or a signal of what the record issued. `i0` is the record's event that it goes back to. -/
structure Hit (W : World k d C) (t : Thread k) (i c o : Nat) (u : Upd) (a i0 : W.E) : Prop where
  root : ∃ j y, W.H.ev i0 = .own t (t, i) j y
  upd : (a = i0 ∧ ∃ sm w v, W.H.ev a = .own t (t, i) 0 (.acc ⟨mb c o, .rmw sm u w v⟩) ∧ (∃ o' sc, sm = .strong (.relaxed, o') sc) ∧ (w = none ∨ w = some .ret)) ∨ ∃ v, W.H.ev a = .unit i0 (.signal (mb c o) u v)

theorem Hit.reads {t : Thread k} {i c o : Nat} {u : Upd} {a i0 : W.E} (h : Hit W t i c o u a i0) : W.H.Reads a ∧ ¬W.H.IsInit a ∧ W.H.upd? a = some u ∧ ∀ l, W.H.In a l ↔ l ∈ mb c o := by
  rcases h.upd with ⟨-, sm, w, v, hv, -⟩ | ⟨v, hv⟩
  · refine ⟨by simp [Exec.Reads, Exec.acc?, hv, Op.reads], not_init_own hv, by simp [Exec.upd?, Exec.acc?, hv], fun l => by simp only [Exec.In, Exec.fp, hv]; exact Iff.rfl⟩
  · refine ⟨by simp [Exec.Reads, Exec.acc?, hv, Op.reads, Access.signal], ?_, by simp [Exec.upd?, Exec.acc?, hv, Access.signal], fun l => by simp only [Exec.In, Exec.fp, hv]; exact Iff.rfl⟩
    rintro ⟨l, v', h'⟩; rw [hv] at h'; cases h'
end World
end Lachesis.MegaMoe
