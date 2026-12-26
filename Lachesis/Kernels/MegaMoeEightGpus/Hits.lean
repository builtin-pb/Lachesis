import Kernels.MegaMoeEightGpus.Site
import Kernels.MegaMoeEightGpus.Ring.Window

/-!
# Events by their places in the records

An event of a world is one of its record's (`World.own_pos`, `World.unit_pos`), and at one place there is one event. `Hit` says that an event updates a barrier word, and from which record. -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec

variable {k : Job} {C : Calls}

/-- A barrier word's bytes. -/
def mb (k : Job) (c o : Nat) : List Loc := (List.range 8).map fun j => sm k c (o + j)

theorem mem_mb {c o c' o' : Nat} : sm k c' o' ∈ mb k c o ↔ c' = c ∧ o ≤ o' ∧ o' < o + 8 := by
  simp only [mb, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨j, h, e⟩; obtain ⟨rfl, rfl⟩ := sm_inj e; exact ⟨rfl, by omega, by omega⟩
  · rintro ⟨rfl, h1, h2⟩; exact ⟨o' - o, by omega, by rw [show o + (o' - o) = o' by omega]⟩

theorem mb_inj {c o c' o' : Nat} (h : mb k c o = mb k c' o') : c = c' ∧ o = o' := by
  have h1 : sm k c o ∈ mb k c' o' := h ▸ mem_mb.2 ⟨rfl, le_rfl, by omega⟩
  have h2 : sm k c' o' ∈ mb k c o := h ▸ mem_mb.2 ⟨rfl, le_rfl, by omega⟩
  obtain ⟨h3, h4, -⟩ := mem_mb.1 h1
  obtain ⟨-, h5, -⟩ := mem_mb.1 h2
  exact ⟨h3, by omega⟩

variable (W : World k C)
namespace World

theorem named : ∃ name : W.E → Name k.Th Loc, Function.Injective name ∧ ∀ e, k.prog.evAt W.X.all (name e) = some ((W.H.ev e).mapE name) := by
  obtain ⟨name, h1, -, h2, -⟩ := W.he; exact ⟨name, h1, h2⟩

variable {W}

/-! ## The bytes that an event touches -/

/-- The byte that a place names. -/
abbrev _root_.Lachesis.MegaMoeEightGpus.Job.byte (k : Job) (l : Loc) : Loc := (ids k.Th (Nat × Nat) (Nat × Nat) Loc k.S.host).byte l
/-- A byte of the launch's allocation `i` is the byte of the memory that it maps. -/
theorem _root_.Lachesis.MegaMoeEightGpus.Job.byte_heap (i b : Nat) : k.byte (k.own (.heap i b)) = (none, .heap (k.g.memory i) b) := by
  show (match (some k.κ.val).bind (k.S.launches[·]?) with | some g => ((none, .heap (g.memory i) b), (g.ℓ.allocs[i]?).elim ((g.multi[i - g.ℓ.allocs.length]?).elim 0 (·.1)) (·.base)) | none => ((some k.κ.val, .heap i b), 0) : Loc × Nat).1 = _
  rw [show (some k.κ.val).bind (k.S.launches[·]?) = some k.g from List.getElem?_eq_getElem k.κ.isLt]

theorem fp_own {e : W.E} {u : k.Th} {r j y} (h : W.H.ev e = .own u r j y) : W.H.fp e = y.fp.map k.byte := Exec.fp_own h
theorem fp_unit {e i0 : W.E} {b : Access Loc W.E .unit} (h : W.H.ev e = .unit i0 b) : W.H.fp e = b.fp.map k.byte := Exec.fp_unit h

/-- Places with one name are touched where they are named. -/
theorem map_lone {fp : List Loc} (h : ∀ l ∈ fp, (ids k.Th (Nat × Nat) (Nat × Nat) Loc k.S.host).Lone l) : fp.map k.byte = fp :=
  (List.map_congr_left fun l hl => (h l hl).byte).trans (List.map_id' _)
theorem fp_own_lone {e : W.E} {u : k.Th} {r j y} (h : W.H.ev e = .own u r j y) (hl : ∀ l ∈ y.fp, (ids k.Th (Nat × Nat) (Nat × Nat) Loc k.S.host).Lone l) : W.H.fp e = y.fp := (fp_own h).trans (map_lone hl)
theorem fp_unit_lone {e i0 : W.E} {b : Access Loc W.E .unit} (h : W.H.ev e = .unit i0 b) (hl : ∀ l ∈ b.fp, (ids k.Th (Nat × Nat) (Nat × Nat) Loc k.S.host).Lone l) : W.H.fp e = b.fp := (fp_unit h).trans (map_lone hl)

/-- An event is at a place with one name where it names it. -/
theorem in_own {e : W.E} {u : k.Th} {r j y} (h : W.H.ev e = .own u r j y) {l : Loc} [hl : (ids k.Th (Nat × Nat) (Nat × Nat) Loc k.S.host).Lone l] : W.H.In e l ↔ l ∈ y.fp := by
  unfold Exec.In; rw [fp_own h]; exact hl.mem
theorem in_unit {e i0 : W.E} {b : Access Loc W.E .unit} (h : W.H.ev e = .unit i0 b) {l : Loc} [hl : (ids k.Th (Nat × Nat) (Nat × Nat) Loc k.S.host).Lone l] : W.H.In e l ↔ l ∈ b.fp := by
  unfold Exec.In; rw [fp_unit h]; exact hl.mem

/-! ## Whose an event is -/

theorem own_pos {e : W.E} {t : Thread k} {r : k.Th × Nat} {j : Nat} {x : Ev Loc} (h : W.H.ev e = .own t r j x) : ∃ (i n : Nat) (rc : Rec), r = (k.th t, i) ∧ (W.runs t)[i]? = some rc ∧ (rc.own[j]?).bind (·[n]?) = some x := by
  obtain ⟨name, -, h2⟩ := W.named
  obtain ⟨i, n, h3, -, h4⟩ := Prog.own_name h2 h
  have h5 := h4
  simp only [ownAt, Option.bind_eq_bind, Option.bind_eq_some_iff] at h5
  obtain ⟨rc, h5, -⟩ := h5
  exact ⟨i, n, rc, h3, h5, (own_of h5).1 h4⟩

/-- **An event at a place of the launch's own is its place's first value or one of its own threads'**: a thread's own, or of what a thread issued. -/
theorem mine {e : W.E} {l : Front.Loc} (hl : W.H.In e (k.own l)) (hn : ∀ i b, l ≠ .heap i b := by intro _ _ h; cases h) :
    (∃ v, W.H.ev e = .init (k.own l) v) ∨ ∃ t : Thread k, W.H.thOf e = some (k.th t) ∧
      ((∃ i j y, W.H.ev e = .own t (t, i) j y ∧ k.own l ∈ y.fp) ∨ ∃ i0 b n x, W.H.ev e = .unit i0 b ∧ k.own l ∈ b.fp ∧ W.H.ev i0 = .own t (t, n) 0 x) := by
  haveI := lone_own k.S (Th := k.Th) (o := some k.κ.val) hn
  obtain ⟨name, -, h2⟩ := W.named
  cases he : W.H.ev e with
  | init l' v =>
    have : k.own l = l' := by simpa [Exec.In, Exec.fp, he] using hl
    exact .inl ⟨v, by rw [this]⟩
  | own u r j y =>
    have hy := (in_own he).1 hl
    obtain ⟨i, n, rfl, -, h4⟩ := Prog.own_name h2 he
    obtain ⟨t, rfl⟩ := Crew.whose W.later h4 hy
    exact .inr ⟨t, by simp [Exec.thOf, he], .inl ⟨i, j, y, rfl, hy⟩⟩
  | unit i0 b =>
    have hb := (in_unit he).1 hl
    obtain ⟨u, n, v, j, rc, b0, h3, h4, h5, h6, h7⟩ := Prog.unit_name h2 he
    obtain ⟨t, rfl⟩ := Crew.whose_unit W.later h4 h5 (congrArg Access.fp h7 ▸ hb : k.own l ∈ b0.fp)
    have h8 := h2 i0
    rw [h6] at h8
    simp only [Prog.evAt, Option.map_eq_some_iff] at h8
    obtain ⟨x, h9, h10⟩ := h8
    have h11 : W.H.ev i0 = .own t (t, n) 0 x := by
      cases h11 : W.H.ev i0 with
      | own t' r' j' x' => rw [h11] at h10; simp only [Event.mapE] at h10; injection h10 with a1 a2 a3 a4; subst a1 a2 a3 a4; rfl
      | init => rw [h11] at h10; cases h10
      | unit => rw [h11] at h10; cases h10
    exact .inr ⟨t, by simp [Exec.thOf, he, h11], .inr ⟨i0, b, n, x, rfl, hb, h11⟩⟩

/-- A record with an event other than a failure is a step's. -/
theorem valid_of_ev {t : Thread k} {i j : Nat} {rc : Rec} {e : W.E} {x : Ev Loc} (h : W.H.ev e = .own t (t, i) j x) (hx : x ≠ .fail) (hr : (W.runs t)[i]? = some rc) : Valid (env k t) (W.st t i) rc (W.st t (i + 1)) := by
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
  have key : ∀ {n x}, ownAt W.X.all t i j n = some x → n = 0 := fun {n x} h => by
    rw [own_of hr, h1] at h
    cases n with
    | zero => rfl
    | succ n => simp at h
  rw [key h5] at h4; rw [key h5'] at h4'
  exact hi (h4.trans h4'.symm)

/-- An event of what a thread of the launch issued (known by a place `k.own l` that it names, or by its issuer): its record, its unit and its place there. -/
theorem unit_pos {e i0 : W.E} {b : Access Loc W.E .unit} (h : W.H.ev e = .unit i0 b) (ho : (∃ l, k.own l ∈ b.fp) ∨ ∃ (t : Thread k) (r : k.Th × Nat) (j : Nat) (y : Ev Loc), W.H.ev i0 = .own t r j y) : ∃ (t : Thread k) (n u j : Nat) (rc : Rec) (b0 : Access Loc Nat .unit) (x : Ev Loc), (W.runs t)[n]? = some rc ∧ (rc.unit[u]?).bind (·[j]?) = some b0 ∧ W.H.ev i0 = .own t (t, n) 0 x ∧ (rc.own[0]?).bind (·[u]?) = some x ∧ b.fp = b0.fp ∧
    (∀ s q v, b0.op = .rmw s q none v → b.op = .rmw s q none v) ∧ (∀ s q w v, b.op = .rmw s q w v → b0.op = .rmw s q w v) ∧ (b.op.writes = b0.op.writes) ∧ (∀ s o v, b0.op = .read s o v ↔ b.op = .read s o v) ∧ (∀ s v, b0.op = .write s v ↔ b.op = .write s v) := by
  obtain ⟨name, hi, h2⟩ := W.named
  obtain ⟨t, n, u, j, rc, b0, h3, h4, h5, h6, h7⟩ := Prog.unit_name h2 h
  obtain ⟨t, rfl⟩ : ∃ t' : Thread k, t = k.th t' := by
    rcases ho with ⟨l, hl⟩ | ⟨t', r, j', y, h0⟩
    · exact Crew.whose_unit W.later h4 h5 (congrArg Access.fp h7 ▸ hl : k.own l ∈ b0.fp)
    · obtain ⟨a, c, -, h12, -⟩ := Prog.own_name h2 h0
      rw [h6] at h12; cases h12; exact ⟨t', rfl⟩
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
  have nm : ∀ {i : W.E} {x : Ev Loc} {t' : k.Th} {m u : Nat}, W.H.ev i = .own t (t, n) 0 x → name i = .own t' m 0 u → t' = k.th t ∧ m = n := fun {i x t' m u} h9 h10 => by
    obtain ⟨a, c, h11, h12, -⟩ := Prog.own_name h2 h9
    rw [h12] at h10; cases h10; cases h11; exact ⟨rfl, rfl⟩
  obtain ⟨rfl, rfl⟩ := nm h0 h6
  obtain ⟨rfl, rfl⟩ := nm h1 h6'
  obtain rfl := Option.some.inj (hr.symm.trans h4)
  obtain rfl := Option.some.inj (hr.symm.trans h4')
  have wr : ∀ {b : Access Loc W.E .unit} {b0 : Access Loc Nat .unit} {f : Nat → Name k.Th Loc}, (⟨b.fp, b.op.mapR name⟩ : Access Loc _ .unit) = ⟨b0.fp, b0.op.mapR f⟩ → b0.fp = b.fp ∧ b0.op.writes = b.op.writes := fun {b b0 f} h => by
    injection h with h8 h9
    refine ⟨h8.symm, ?_⟩
    rcases b with ⟨fp, op⟩; rcases b0 with ⟨fp0, op0⟩
    simp only at h9 ⊢
    cases op <;> cases op0 <;> simp [Op.mapR, Op.writes] at h9 ⊢
  obtain ⟨rfl, rfl⟩ := key h5 h5' (wr h7).1 (wr h7').1 (wr h7).2 (wr h7').2
  exact hi (h3.trans h3'.symm)

/-- **Event `a` updates the word at place `o` of block `c`** by `u`: an arrival of record `i` of thread `t` itself, or a signal of what the record issued. `i0` is the record's event that it goes back to. -/
structure Hit (W : World k C) (t : Thread k) (i c o : Nat) (u : Upd) (a i0 : W.E) : Prop where
  root : ∃ j y, W.H.ev i0 = .own t (t, i) j y
  upd : (a = i0 ∧ ∃ sm w v, W.H.ev a = .own t (t, i) 0 (.acc ⟨mb k c o, .rmw sm u w v⟩) ∧ (∃ o' sc, sm = .strong (.relaxed, o') sc) ∧ (w = none ∨ w = some .ret)) ∨ ∃ v, W.H.ev a = .unit i0 (.signal (mb k c o) u v)

theorem mb_lone {c o : Nat} : ∀ l ∈ mb k c o, (ids k.Th (Nat × Nat) (Nat × Nat) Loc k.S.host).Lone l := fun l hl => by
  obtain ⟨j, -, rfl⟩ := List.mem_map.1 hl; infer_instance

theorem Hit.reads {t : Thread k} {i c o : Nat} {u : Upd} {a i0 : W.E} (h : Hit W t i c o u a i0) : W.H.Reads a ∧ ¬W.H.IsInit a ∧ W.H.upd? a = some u ∧ ∀ l, W.H.In a l ↔ l ∈ mb k c o := by
  rcases h.upd with ⟨-, sm, w, v, hv, -⟩ | ⟨v, hv⟩
  · exact ⟨by simp [Exec.Reads, Exec.acc?, hv, Op.reads], not_init_own hv, by simp [Exec.upd?, Exec.acc?, hv], fun l => by unfold Exec.In; rw [fp_own_lone hv mb_lone]; exact Iff.rfl⟩
  · refine ⟨by simp [Exec.Reads, Exec.acc?, hv, Op.reads, Access.signal], ?_, by simp [Exec.upd?, Exec.acc?, hv, Access.signal], fun l => by unfold Exec.In; rw [fp_unit_lone hv mb_lone]; exact Iff.rfl⟩
    rintro ⟨l, v', h'⟩; rw [hv] at h'; cases h'
end World
end Lachesis.MegaMoeEightGpus
