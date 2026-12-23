import Model.Prog
import Proofs.Kit.Ranked

/-!
# Kernel proofs: a step-by-step run is admitted

**A step-by-step run** executes one access of a byte at a time, each read taking the latest write of each byte. It
is no new machine: it is a rank `rk` of the model's own execution (`Seq`): overlapping events apart, the initial values first,
program order, an issue before its unit's events, the model's dependencies (`Exec.Dep`),
an access before its completion (`Exec.CompletedBy`), pipelined pairs (`Exec.Pipe`); each read returns, at each byte, the write
of it ranked last before the read (`Latest`, `rv`); coherence and the Fence-SC order are the rank order; every blocking
read answers true. Memory changes at once and every read sees the latest write: sequential consistency, scheduled.

**(A) Such a run of a program is admitted** (`admitted`): `Seq.ranked` reads `Ranked`'s fields off `Seq` where every
byte read has an initial write, as an execution of a program's runs has (`inits`), and `Ranked.admitted` derives every
axiom; a read with a write of its byte ranked before it has a latest one (`latest_total`). `Seq` is `Ranked` stated by
its latest writes (`Latest` gives `Ranked`'s `last`, `rf_wf`, `rf_total` and `rf_unique`).

**What it leaves out.**
* A run stopped inside a record: `admitted` is stated of an execution of runs of whole records (`Prog.Executes`). Some
  events of a record, a hang's events done, are admitted through `Seq.ranked` given their initial values
  (`Real.On.admitted`).
* A run whose completion comes before a bulk reduction's element in time, which the model admits (D-RC drops only
  that time edge, `Enables`), has no single rank: causality still orders the element before its completion
  (`Exec.Carries`, through `rep`), so one rank cannot serve as both time and causality.
* Weak runs: a `Seq` is sequentially consistent, so it shows no outcome only a weak run gives; an `allowed` litmus
  outcome still needs its own witness.
-/

namespace Lachesis.Gen

open Lachesis Lachesis.Exec

section Seq

variable {I : Ids} [I.One] {E : Type} (G : Exec I E)

/-- `w` is the write of byte `l` ranked last before read `r`. -/
def Latest (rk : E → Nat) (w : E) (l : I.Loc) (r : E) : Prop :=
  G.Reads r ∧ ¬G.IsInit r ∧ G.In r l ∧ G.Writes w ∧ G.In w l ∧ rk w < rk r ∧
    ∀ w', G.Writes w' → G.In w' l → rk w' < rk r → rk w' ≤ rk w

/-- **A step-by-step run, as a rank of the execution**: one access of a byte at a time (`ne`; events of no common byte
may share a rank, as they commute), the initial values first, then every order a machine running one event at a time
follows; each read returns the latest write of each byte (`rf`, `rv`); coherence and the Fence-SC order are the rank
order; a blocking read answers true. -/
structure Seq (rk : E → Nat) : Prop where
  ne : ∀ a b, G.Overlap a b → a ≠ b → rk a ≠ rk b
  sc_ne : ∀ a b, G.ScFence a → G.ScFence b → a ≠ b → rk a ≠ rk b
  init : ∀ a b, G.IsInit a → G.Overlap a b → a ≠ b → rk a < rk b
  po : ∀ a b, G.po a b → rk a < rk b
  unit : ∀ u i, G.issueOf u = some i → rk i < rk u
  dep : ∀ a b, G.Dep a b → rk a < rk b
  rep : ∀ a s, G.CompletedBy a s → rk a < rk s
  pipe : ∀ x y, G.Pipe x y → rk x < rk y
  rf : ∀ w l r, G.rf w l r ↔ Latest G rk w l r
  rv : ∀ r, G.Reads r → ¬G.IsInit r → G.Returns (fun w l => G.rf w l r) (G.fp r) (G.rv r)
  co : ∀ a b, G.co a b ↔ G.Writes a ∧ G.Writes b ∧ G.Overlap a b ∧ rk a < rk b
  sc : ∀ a b, G.sc a b ↔ G.ScFence a ∧ G.ScFence b ∧ rk a < rk b
  answers : G.WaitsSatisfied

variable {G}

/-- An initial value's event is an initial write of its location. -/
theorem of_init {a : E} {l : I.Loc} {v} (h : G.ev a = .init l v) : G.IsInit a ∧ G.Writes a ∧ G.In a l :=
  ⟨⟨l, v, h⟩, by simp [Exec.Writes, Exec.acc?, h], by simp [Exec.In, Exec.fp, h]⟩

/-- **A read has a latest write** of each byte some write of it ranked before the read gives. -/
theorem latest_total {rk : E → Nat} {a r : E} {l : I.Loc} (hr : G.Reads r) (hni : ¬G.IsInit r) (hl : G.In r l)
    (ha : G.Writes a) (hal : G.In a l) (hlt : rk a < rk r) : ∃ w, Latest G rk w l r := by
  classical
  let p := fun k => ∃ w, G.Writes w ∧ G.In w l ∧ rk w < rk r ∧ rk w = k
  obtain ⟨w, hw, hwl, hwr, hwk⟩ := Nat.findGreatest_spec (P := p) (le_of_lt hlt) ⟨a, ha, hal, hlt, rfl⟩
  refine ⟨w, hr, hni, hl, hw, hwl, hwr, fun w' hw' hl' hlt' => ?_⟩
  rw [hwk]
  exact Nat.le_findGreatest (le_of_lt hlt') ⟨w', hw', hl', hlt', rfl⟩

/-- **`Seq` is `Ranked`** where every byte a read reads has an initial write. -/
theorem Seq.ranked {rk : E → Nat} (h : Seq G rk)
    (hi : ∀ r l, G.Reads r → ¬G.IsInit r → G.In r l → ∃ a, G.IsInit a ∧ G.Writes a ∧ G.In a l) :
    Ranked.Ranked G rk := by
  have ni (r : E) (hr : G.Reads r) : ¬G.IsInit r := by
    rintro ⟨_, _, he⟩
    simp [Exec.Reads, Exec.acc?, he] at hr
  refine ⟨h.ne, h.po, h.dep, h.unit, h.pipe, h.rep, h.co, h.sc, h.sc_ne,
    fun w l r hrf w' hw' hl' hlt => ?_,
    fun a b hi _ => h.init a b hi, fun w l r hrf => ?_, fun r l hr hl => ?_,
    fun w w' l r h1 h2 => ?_, fun r hr => h.rv r hr (ni r hr), h.answers⟩
  · obtain ⟨-, -, -, hw, hl, -, hmax⟩ := (h.rf w l r).1 hrf
    by_cases he : w' = w
    · exact .inl he
    · exact .inr (Nat.lt_of_le_of_ne (hmax w' hw' hl' hlt) (h.ne w' w ⟨l, hl', hl⟩ he))
  · obtain ⟨hr, -, hrl, hw, hl, -⟩ := (h.rf w l r).1 hrf
    exact ⟨hw, hr, hl, hrl⟩
  · have hni := ni r hr
    obtain ⟨a, hai, haw, hal⟩ := hi r l hr hni hl
    obtain ⟨w, hw⟩ := latest_total hr hni hl haw hal (h.init a r hai ⟨l, hal, hl⟩ fun he => hni (he ▸ hai))
    exact ⟨w, (h.rf w l r).2 hw⟩
  · obtain ⟨-, -, -, hw1, hl1, hlt1, hm1⟩ := (h.rf w l r).1 h1
    obtain ⟨-, -, -, hw2, hl2, hlt2, hm2⟩ := (h.rf w' l r).1 h2
    have := hm1 w' hw2 hl2 hlt2
    have := hm2 w hw1 hl1 hlt1
    by_contra hne
    exact h.ne w w' ⟨l, hl1, hl2⟩ hne (by omega)

end Seq

variable {Th Cta Clu L R : Type} [DecidableEq Th] [DecidableEq Cta] [DecidableEq Clu] [DecidableEq L] [DecidableEq R]
  [Inhabited Cta] [Inhabited Clu] [Inhabited L]

/-- An execution of a program's runs has every location's initial value. -/
theorem inits {P : Prog Th Cta Clu L R} {runs : Th → List (StepOut L)} {E : Type} {G : Exec (ids Th Cta Clu L) E}
    (hx : P.Executes runs G) (l : L) : ∃ a, G.ev a = .init l (P.init l) := by
  obtain ⟨name, -, hcov, hn, -⟩ := hx
  obtain ⟨e, he⟩ := hcov (.init l) (by simp [Prog.evAt])
  have h := hn e
  rw [he] at h
  refine ⟨e, ?_⟩
  cases hg : G.ev e with
  | init l' v =>
    rw [hg] at h; simp only [Prog.evAt, Event.mapE, Option.some.injEq, Event.init.injEq] at h
    obtain ⟨rfl, rfl⟩ := h; rfl
  | own => rw [hg] at h; simp [Prog.evAt, Event.mapE] at h
  | unit => rw [hg] at h; simp [Prog.evAt, Event.mapE] at h

/-- **(A) A step-by-step run of a program is admitted.** -/
theorem admitted {P : Prog Th Cta Clu L R} {runs : Th → List (StepOut L)} {E : Type} {G : Exec (ids Th Cta Clu L) E}
    {rk : E → Nat} (hx : P.Executes runs G) (h : Seq G rk) : G.Admitted :=
  (h.ranked fun _ l _ _ _ => let ⟨a, ha⟩ := inits hx l; ⟨a, of_init ha⟩).admitted

end Lachesis.Gen
