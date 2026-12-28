import Kernels.FA4Causal.Ring.Plan

/-!
# Barrier plans across launches

Extension of the protocol in `Kernels.FA4Causal.Ring`. Keep its labels, word
isolation, test operands and phase arithmetic. The ordering argument works
with arbitrary host mappings. The client uses `Launches.lone` when
establishing isolation of shared bytes.

Relaxed arrivals, e.g. the remote arm at +344, count even though observing
one does not itself give synchronization. The completion on the same word
does release. A wait can hear it even when the arm comes last.

The first Q fill includes K and the first dO fill includes V. Let shape
specify the participants and expected bytes separately for every phase.
All phases agree on the empty state. Thus a completion can reset the
counter before the next fill with a different list of transactions.
-/

namespace Lachesis.Exec.Ring

variable {I : Ids} {E W : Type} {G : Exec I E}

def Arrival (G : Exec I E) (a : E) (u : Upd) : Prop :=
  ∃ (p : Perf) (sc : Scope) (o : Wr) (b : Option (Use p)) (v : Val),
    G.acc? a = some ⟨p, .rmw (.strong (.relaxed, o) sc) u b v⟩ ∧
    (match b with | some (.wait _) => False | _ => True)

/-- A successful parity wait can have either read order. -/
def Blocking (G : Exec I E) (q : E) (c : Cond) : Prop :=
  ∃ t r k fp rd sc v, G.ev q = .own t r k (.acc ⟨fp, .read (.strong rd sc) (.wait c) v⟩)

namespace Plan

def Check (P : Plan W E) (G : Exec I E) (w : W) (m : Nat) (q : E) : Prop :=
  ((P.mode w).named = false ∧ Blocking G q (.parity (m % 2 == 0))) ∨
  ((P.mode w).named = true ∧ ∃ j p a, m = j + 1 ∧ P.arr w j p a ∧ G.Cause a q ∧
    Acquire G q (.past (G.rv a).phase))

/-- Count every seat. The endpoints must be morally strong for observation
and a release is needed for direct synchronization. -/
def Observed (P : Plan W E) (shape : W → Nat → Mode) (G : Exec I E) (w : W) (m : Nat) (q : E) : Prop :=
  ∀ j, j < m → ∀ p, p < (shape w j).slots → ∃ a, P.arr w j p a ∧ G.Before a q ∧ (G.MorallyStrong a q → G.Obs a q ∧ (G.rel a → G.acq q → G.Sync a q))

def Previous (P : Plan W E) (shape : W → Nat → Mode) (G : Exec I E) (e : E) : Prop :=
  ∀ w m q, P.wait w m q → G.Before q e → P.Observed shape G w m q

structure Protocol (P : Plan W E) (shape : W → Nat → Mode) (G : Exec I E) : Prop where
  finite : Set.Finite {e | ¬G.IsInit e}
  down : ∀ {a b}, G.Before a b → P.dom b → P.dom a
  domArr : ∀ {w a}, P.Arr w a → P.dom a
  domWait : ∀ {w q}, P.Wait w q → P.dom q
  valid : ∀ w m, (shape w m).Valid
  empty : ∀ w m k, (shape w m).state k ∅ = (P.mode w).state k ∅
  word : ∀ w, P.Active w → ∃ z, P.Word G w z
  bounds : ∀ {w m p a}, P.arr w m p a → p < (shape w m).slots
  unique : ∀ {w m p a b}, P.arr w m p a → P.arr w m p b → a = b
  seat : ∀ {w m p j r a}, P.arr w m p a → P.arr w j r a → m = j ∧ p = r
  update : ∀ {w m p a}, P.arr w m p a → Arrival G a ((shape w m).upd p)
  test : ∀ {w m q}, P.wait w m q → P.Check G w m q
  reuse : ∀ {w m p a}, P.arr w (m+1) p a → P.Previous shape G a → ∃ q, P.wait w (m+1) q ∧ G.Before q a
  floor : ∀ {w j q}, P.wait w (j+2) q → (P.mode w).named = false → ∃ r, P.wait w (j+1) r ∧ G.po r q

end Plan

variable {a q : E} {u : Upd} {c : Cond}

structure Change (G : Exec I E) (a : E) (u : Upd) : Prop where
  reads : G.Reads a
  writes : G.Writes a
  ni : ¬G.IsInit a
  obj : G.obj a
  value : G.wv a = (u.eval (G.rv a)).getD (G.rv a)
  defined : (u.eval (G.rv a)).isSome → ∀ x ∈ G.acc? a, x.2.defined
  update : G.upd? a = some u

theorem Arrival.modifies (h : Arrival G a u) (ho : u.obj) : Change G a u := by
  obtain ⟨p, sc, o, b, v, ha, _⟩ := h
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
theorem Arrival.plain {d : Mode} {p : Nat} (h : Arrival G a (d.upd p)) : G.tcgen05 a = false :=
  tcgen05_upd (Mode.upd_plain d p) (h.modifies (Mode.upd_obj ..)).update

structure Answer (G : Exec I E) (q : E) (c : Cond) : Prop where
  reads : G.Reads q
  ni : ¬G.IsInit q
  readOnly : ¬G.Writes q
  blocks : G.blocks q
  head : G.HeadsAcquire q
  answers : c.eval (G.rv q) = some true
  defined : ∀ x ∈ G.acc? q, x.2.defined
  query : ∀ b, c = .parity b → ∃ x ∈ G.acc? q, x.2.query ∧ x.2.answers

theorem Acquire.blocking (h : Acquire G q c) : Blocking G q c := by
  obtain ⟨t,r,k,fp,sc,v,h⟩ := h
  exact ⟨t,r,k,fp,.acquire,sc,v,h⟩

/-- A successful return answers the condition, independently of its order. -/
theorem Blocking.facts (h : Blocking G q c) (ha : G.Admitted) : Answer G q c := by
  obtain ⟨t,r,k,fp,rd,sc,v,hq⟩ := h
  have hacc : G.acc? q = some ⟨.thread, .read (.strong rd sc) (.wait c) v⟩ := by simp [acc?, hq]
  have ans := ha.waitsSatisfied q _ (Option.mem_def.mpr hacc) (by rfl)
  have hev : c.eval v = some true := by simpa [Op.answers] using ans
  refine ⟨by simp [Reads, hacc, Op.reads], not_init_own hq, by simp [Writes,hq,acc?,Op.writes],
    by simp [blocks, hacc, Op.blocks], ⟨_, Option.mem_def.mpr hacc, rfl, fun _ => rfl⟩,
    by simpa [rv, hacc, Op.rv?], ?_, ?_⟩
  · simp [hacc, Op.defined, hev]
  · rintro b rfl
    exact ⟨_, Option.mem_def.mpr hacc, rfl, ans⟩

/-- What it reads is the object's state. -/
theorem Blocking.object (h : Blocking G q c) (hc : c.obj) : G.obj q := by
  obtain ⟨t,r,k,fp,rd,sc,v,hq⟩ := h
  simpa [Exec.obj, acc?, hq, Op.obj] using hc

namespace Plan
variable {P : Plan W E} {shape : W → Nat → Mode} {w : W} {m p : Nat}

theorem Protocol.named (H : P.Protocol shape G) (w : W) (m : Nat) :
    (shape w m).named = (P.mode w).named := by
  have he := H.empty w m 0
  cases h₁ : shape w m <;> cases h₂ : P.mode w <;>
    simp [h₁, h₂, Mode.state, Mode.named] at he ⊢

theorem Protocol.modifies (H : P.Protocol shape G) (h : P.Arr w a) :
    ∃ u, Change G a u := by
  obtain ⟨m,p,h⟩ := h
  exact ⟨_, (H.update h).modifies (Mode.upd_obj ..)⟩

theorem Protocol.returns (H : P.Protocol shape G) (ha : G.Admitted) (h : P.Wait w q) :
    ∃ c, Answer G q c := by
  obtain ⟨m,h⟩ := h
  rcases H.test h with ⟨_,h⟩ | ⟨_,_,_,_,_,_,_,h⟩
  · exact ⟨_, h.facts ha⟩
  · exact ⟨_, h.blocking.facts ha⟩

end Plan

end Lachesis.Exec.Ring
