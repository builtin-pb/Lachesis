import Kernels.MegaMoe.Ring2.Word

/-!
# A labelled barrier protocol

The labels come from a program's trace, independently of the values read.
`Rules` relates them to an actual execution. It allows incomplete phases:
at most one update per (word, phase, seat), with no totality requirement.
A returned wait will prove totality for the phases it requires.

The two induction premises are local to one event. A phase may be reused
after a return path through any words. The path is allowed to use the
effects of earlier returned waits only. A parity wait needs a lower bound,
supplied by the thread's preceding wait on the same word.
-/

namespace Lachesis.Exec.Ring2

variable {I : Ids} [I.One] {E W : Type} {G : Exec I E}

/-- The phase of an update starts at zero. The number on a wait counts
completed phases, so the wait of number one needs phase zero's updates. -/
structure Plan (W E : Type) where
  mode : W → Nat → Mode
  arr : W → Nat → Nat → E → Prop
  wait : W → Nat → E → Prop

def Mode.named : Mode → Bool
  | .bar .. => true
  | _ => false

def Update (G : Exec I E) (a : E) (u : Upd) : Prop :=
  ∃ (p : Perf) (o : Wr) (sc : Scope) (b : Option (Use p)) (v : Val),
    G.acc? a = some ⟨p, .rmw (.strong (.relaxed, o) sc) u b v⟩ ∧
    (match b with | some (.wait _) => False | _ => True)

/-- A blocking read, including the second record of `waitLoop`. -/
def Acquire (G : Exec I E) (q : E) (c : Cond) : Prop :=
  ∃ t r k fp o sc v, G.ev q = .own t r k (.acc ⟨fp, .read (.strong o sc) (.wait c) v⟩)

namespace Plan

def Arr (P : Plan W E) (w : W) (a : E) : Prop := ∃ m p, P.arr w m p a

def Wait (P : Plan W E) (w : W) (q : E) : Prop := ∃ m, P.wait w m q

def Active (P : Plan W E) (w : W) : Prop := ∃ e, P.Arr w e ∨ P.Wait w e

/-- What a return establishes for every contributor, including unit signals; an arrival whose scope leaves the waiting thread out is counted, and tells nothing. -/
def Reached (P : Plan W E) (G : Exec I E) (w : W) (m : Nat) (q : E) : Prop :=
  ∀ j, j < m → ∀ p, p < (P.mode w j).slots → ∃ a, P.arr w j p a ∧ G.Before a q ∧ (G.MorallyStrong a q → G.Obs a q ∧ (G.rel a → G.acq q → G.Sync a q))

def Earlier (P : Plan W E) (G : Exec I E) (e : E) : Prop :=
  ∀ w m q, P.wait w m q → G.Before q e → P.Reached G w m q

/-- Initialization and isolation of one word. For named barriers `z` is
the launch's initial write, for mbarriers the result of `mbarrier.init`. -/
structure Word (P : Plan W E) (G : Exec I E) (w : W) (z : E) : Prop where
  byte : ∃ l, G.In z l
  writes : G.Writes z
  fresh : ¬G.Reads z
  value : G.wv z = (P.mode w 0).state 0 ∅
  cover : ∀ a, G.Writes a → G.Overlap a z → P.Earlier G a →
    (G.IsInit a ∧ ¬G.IsInit z) ∨ a = z ∨ P.Arr w a
  first : ∀ b, G.Reads b → (G.obj b ∨ G.blocks b) → G.SameFp b z → ¬G.IsInit b → G.IsInit z ∨ G.Cause z b
  arr : ∀ a, P.Arr w a → G.SameFp a z
  wait : ∀ q, P.Wait w q → G.SameFp q z
  atomic : ∀ a, P.Arr w a → ∀ b, G.Reads b → (G.obj b ∨ G.blocks b) → G.SameFp b z → ¬G.IsInit b → G.AtomicWith a b

/-- The test operand at a parity wait, or the earlier arrival of `bar.sync`
whose phase the wait tests. -/
def Test (P : Plan W E) (G : Exec I E) (w : W) (m : Nat) (q : E) : Prop :=
  ((P.mode w m).named = false ∧ Acquire G q (.parity (m % 2 == 0))) ∨
  ((P.mode w m).named = true ∧ ∃ j p a, m = j + 1 ∧ P.arr w j p a ∧ G.Cause a q ∧
    Acquire G q (.past (G.rv a).phase))

structure Rules (P : Plan W E) (G : Exec I E) : Prop where
  finite : Set.Finite {e | ¬G.IsInit e}
  valid : ∀ w m, (P.mode w m).Valid
  /-- What a phase leaves is what the next begins with. -/
  next : ∀ w m, (P.mode w m).state (m+1) ∅ = (P.mode w (m+1)).state (m+1) ∅
  word : ∀ w, P.Active w → ∃ z, P.Word G w z
  bounds : ∀ {w m p a}, P.arr w m p a → p < (P.mode w m).slots
  unique : ∀ {w m p a b}, P.arr w m p a → P.arr w m p b → a = b
  seat : ∀ {w m p j r a}, P.arr w m p a → P.arr w j r a → m = j ∧ p = r
  update : ∀ {w m p a}, P.arr w m p a → Update G a ((P.mode w m).upd p)
  test : ∀ {w m q}, P.wait w m q → P.Test G w m q
  reuse : ∀ {w m p a}, P.arr w (m+1) p a → P.Earlier G a → ∃ q, P.wait w (m+1) q ∧ G.Before q a
  floor : ∀ {w j q}, P.wait w (j+2) q → (P.mode w (j+2)).named = false → ∃ r, P.wait w (j+1) r ∧ G.po r q

end Plan

variable {a q : E} {u : Upd} {c : Cond}

structure Modifies (G : Exec I E) (a : E) (u : Upd) : Prop where
  reads : G.Reads a
  writes : G.Writes a
  ni : ¬G.IsInit a
  obj : G.obj a
  value : G.wv a = (u.eval (G.rv a)).getD (G.rv a)
  defined : (u.eval (G.rv a)).isSome → ∀ x ∈ G.acc? a, x.2.defined
  update : G.upd? a = some u

theorem Update.modifies (h : Update G a u) (ho : u.obj) : Modifies G a u := by
  obtain ⟨p, o, sc, b, v, ha, _⟩ := h
  have hn : ¬G.IsInit a := by
    rintro ⟨l, v', h⟩
    simp [acc?, h] at ha
  have hw : G.Writes a := by
    unfold Writes
    split
    · trivial
    · simp [ha, Op.writes]
  refine ⟨by simp [Reads, ha, Op.reads], hw, hn, by simp [obj, ha, Op.obj, ho], ?_, ?_, ?_⟩
  · unfold wv
    rw [ha]
    cases he : G.ev a with
    | init => exact (hn ⟨_, _, he⟩).elim
    | _ => simp [rv, ha, Op.rv?]
  · simp only [ha, Option.mem_def, Option.some.injEq, rv, Op.rv?]
    rintro h x rfl
    exact h
  · simp [upd?, ha]

/-- An arrival is ordinary: it updates its barrier, not an allocator. -/
theorem Update.plain {d : Mode} {p : Nat} (h : Update G a (d.upd p)) : G.tcgen05 a = false :=
  tcgen05_upd (Mode.upd_plain d p) (h.modifies (Mode.upd_obj ..)).update

structure Return (G : Exec I E) (q : E) (c : Cond) : Prop where
  reads : G.Reads q
  ni : ¬G.IsInit q
  readOnly : ¬G.Writes q
  blocks : G.blocks q
  head : G.HeadsAcquire q
  answers : c.eval (G.rv q) = some true
  defined : ∀ x ∈ G.acc? q, x.2.defined
  query : ∀ b, c = .parity b → ∃ x ∈ G.acc? q, x.2.query ∧ x.2.answers

theorem Acquire.returns (h : Acquire G q c) (ha : G.Admitted) : Return G q c := by
  obtain ⟨t,r,k,fp,o,sc,v,hq⟩ := h
  have hacc : G.acc? q = some ⟨.thread, .read (.strong o sc) (.wait c) v⟩ := by simp [acc?, hq]
  have ans := ha.waitsSatisfied q _ (Option.mem_def.mpr hacc) (by rfl)
  have hev : c.eval v = some true := by simpa [Op.answers] using ans
  refine ⟨by simp [Reads, hacc, Op.reads], not_init_own hq, by simp [Writes,hq,acc?,Op.writes],
    by simp [blocks, hacc, Op.blocks], ⟨_, Option.mem_def.mpr hacc, rfl, fun _ => rfl⟩,
    by simpa [rv, hacc, Op.rv?], ?_, ?_⟩
  · simp [hacc, Op.defined, hev]
  · rintro b rfl
    exact ⟨_, Option.mem_def.mpr hacc, rfl, ans⟩

/-- What it reads is the object's state. -/
theorem Acquire.obj (h : Acquire G q c) (hc : c.obj) : G.obj q := by
  obtain ⟨t,r,k,fp,o,sc,v,hq⟩ := h
  simpa [Exec.obj, acc?, hq, Op.obj] using hc

/-- A return is ordinary: it only reads. -/
theorem Return.plain (h : Return G q c) : G.tcgen05 q = false := tcgen05_read h.reads h.readOnly

namespace Plan
variable {P : Plan W E} {w : W} {m p : Nat}

/-- A word's phases are all of a ring, or all of a named barrier. -/
theorem Rules.named (H : P.Rules G) (w : W) (m : Nat) : (P.mode w m).named = (P.mode w 0).named := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [← ih]
    have h := H.next w m
    cases h1 : P.mode w m <;> cases h2 : P.mode w (m+1) <;> rw [h1, h2] at h <;> first | rfl | (simp [Mode.state] at h)

theorem Rules.modifies (H : P.Rules G) (h : P.Arr w a) :
    ∃ u, Modifies G a u := by
  obtain ⟨m,p,h⟩ := h
  exact ⟨_, (H.update h).modifies (Mode.upd_obj ..)⟩

theorem Rules.returns (H : P.Rules G) (ha : G.Admitted) (h : P.Wait w q) :
    ∃ c, Return G q c := by
  obtain ⟨m,h⟩ := h
  rcases H.test h with ⟨_,h⟩ | ⟨_,_,_,_,_,_,_,h⟩ <;> exact ⟨_, h.returns ha⟩

theorem Rules.arr_plain (H : P.Rules G) (h : P.arr w m p a) : G.tcgen05 a = false := (H.update h).plain

theorem Rules.wait_plain (H : P.Rules G) (ha : G.Admitted) (h : P.Wait w q) : G.tcgen05 q = false :=
  (H.returns ha h).choose_spec.plain

end Plan

end Lachesis.Exec.Ring2
