import Proofs.Kit.Kit
import Proofs.Kit.Ordinary

/-!
# Kernel proofs: threads that share no data they write

One thread may update bytes it reads. Other threads may share its read-only inputs. In some kernels studied,
such as CUTLASS's gather and SSD cumsum kernels, all inputs are read-only. The proof uses one ownership predicate in
either case.
* `Sep` gives the bytes each operation may read and each thread may write. Its events are exits, weak loads,
  `ld.global.nc` reads and weak stores of grid-wide bytes (`Ev.Sep`). No record starts a unit.
* `Sep.safe` requires each read to name initialized bytes. Each must be read-only or, for ordinary loads, owned
  by the reader. Two accesses to a byte, one a write, then belong to its owner and follow program order.
  The events of a single stage of a record have disjoint footprints.
* `Runs.sep`: runs of calm code whose loads and stores reach unaliased windows (`Env.Unaliased`: grid-wide bytes,
  one address's each) have `Sep`'s events, two of one record and stage apart (`valid_sep`, by instruction).
-/

namespace Lachesis

open Lachesis.Front Lachesis.Exec

set_option linter.unusedSectionVars false

/-- An event of a kernel whose threads share no data they write: its exit, or a weak load, an `ld.global.nc` read or
a weak store, of grid-wide bytes. -/
def Ev.Sep (x : Ev Loc) : Prop :=
  x = .exit ∨ ∃ fp, (∀ l ∈ fp, l.ByteAt none) ∧
    ((∃ v, x = .acc ⟨fp, .read .weak .ret v⟩) ∨ (∃ v, x = .acc ⟨fp, .nc v⟩) ∨ ∃ n, x = .acc ⟨fp, .write .weak n⟩)

theorem Ev.Sep.blocks {x : Ev Loc} (h : x.Sep) : ∀ fp (a : Op Empty .thread), x = .acc ⟨fp, a⟩ → a.blocks = false := by
  rintro fp a rfl
  rcases h with h | ⟨fp', -, ⟨v, h⟩ | ⟨v, h⟩ | ⟨n, h⟩⟩ <;> cases h <;> rfl

variable {ℓ : KLaunch} {d : KDecoded} {E : Type} {X : Exec (ids (Fin ℓ.nctas × Fin ℓ.nthreads) Nat Nat Loc) E}

/-- A thread writes only its own bytes. No byte has two owners or is both owned and read-only. The predicate
`read` bounds what each thread can read, by default just the read-only bytes. For in-place updates `Sep.safe` also
allows an ordinary load to read the thread's own initialized bytes. -/
structure Sep (runs : Fin ℓ.nctas × Fin ℓ.nthreads → List (StepOut Loc)) (own : Fin ℓ.nctas × Fin ℓ.nthreads → Loc → Prop)
    (ro : Loc → Prop) (read : Fin ℓ.nctas × Fin ℓ.nthreads → Op Empty .thread → Loc → Prop := fun _ _ => ro) : Prop where
  units : ∀ t, ∀ r ∈ runs t, r.unit = []
  ev : ∀ t i k j x, (i, k, j, x) ∈ positions (runs t) → x.Sep
  rd : ∀ t i k j fp (o : Op Empty .thread), (i, k, j, .acc ⟨fp, o⟩) ∈ positions (runs t) → o.reads → ∀ l ∈ fp, read t o l
  wr : ∀ t i k j fp (o : Op Empty .thread), (i, k, j, .acc ⟨fp, o⟩) ∈ positions (runs t) → o.writes → ∀ l ∈ fp, own t l
  apart : ∀ t i k j j' x y, (i, k, j, x) ∈ positions (runs t) → (i, k, j', y) ∈ positions (runs t) → j ≠ j' →
    ∀ l ∈ x.fp, l ∉ y.fp
  disj : ∀ t t' l, own t l → own t' l → t = t'
  own_ro : ∀ t l, own t l → ¬ro l

variable {runs : Fin ℓ.nctas × Fin ℓ.nthreads → List (StepOut Loc)} {own : Fin ℓ.nctas × Fin ℓ.nthreads → Loc → Prop}
  {ro : Loc → Prop} {read : Fin ℓ.nctas × Fin ℓ.nthreads → Op Empty .thread → Loc → Prop}

/-- **What an event of separated runs is**: an initial value, or an event at a position of a thread's runs. -/
theorem Sep.cases (hs : Sep runs own ro read) {name : E → Name (Fin ℓ.nctas × Fin ℓ.nthreads) Loc}
    (hn : ∀ e, (ℓ.prog d).evAt runs (name e) = some ((X.ev e).mapE name)) (e : E) :
    (∃ l, X.ev e = .init l (ℓ.init d l)) ∨ ∃ t i k j x, (i, k, j, x) ∈ positions (runs t) ∧ name e = .own t i k j ∧
      X.ev e = .own t (t, i) k x ∧ x.Sep := by
  rcases Prog.event_cases hn (no_unit_of hs.units) e with ⟨l, -, h⟩ | ⟨t, i, k, j, x, hm, hnm, h⟩
  · exact .inl ⟨l, h⟩
  · exact .inr ⟨t, i, k, j, x, hm, hnm, h, hs.ev t i k j x hm⟩

/-- **No hang where nothing blocks**: no record starts a unit and no thread's access blocks (`not_hang`), in any
execution of the runs. -/
theorem calm_not_hang (hu : ∀ t, ∀ r ∈ runs t, r.unit = [])
    (hb : ∀ t i k j fp (a : Op Empty .thread), (i, k, j, .acc ⟨fp, a⟩) ∈ positions (runs t) → a.blocks = false)
    (hx : (ℓ.prog d).Executes runs X) (D : E → Prop) : ¬X.HangAt D := by
  obtain ⟨name, -, -, hn, -⟩ := hx
  refine not_hang (fun e => ?_)
  rcases Prog.event_cases hn (no_unit_of hu) e with ⟨l, -, h⟩ | ⟨t, i, k, j, x, hm, -, h⟩
  · simp [Exec.blocks, h, Exec.acc?]
  · cases x with
    | acc a => obtain ⟨fp, a⟩ := a; simp [Exec.blocks, h, Exec.acc?, hb t i k j fp a hm]
    | _ => simp [Exec.blocks, h, Exec.acc?]

section Exec

variable (hx : (ℓ.prog d).Executes runs X) (hs : Sep runs own ro read)
include hx hs

/-- Two events at one position are one. -/
theorem Sep.eq_of_pos {a b : E} {t : Fin ℓ.nctas × Fin ℓ.nthreads} {i k : Nat} {x y : Ev Loc}
    (ha : X.ev a = .own t (t, i) k x) (hb : X.ev b = .own t (t, i) k y) (hj : ∀ j j', (i, k, j, x) ∈ positions (runs t) →
      (i, k, j', y) ∈ positions (runs t) → j = j') : a = b := by
  obtain ⟨name, hinj, -, hn, -⟩ := hx
  rcases hs.cases hn a with ⟨l, h⟩ | ⟨t1, i1, k1, j1, x1, hm1, hn1, h1, -⟩ <;> rw [ha] at * <;> try cases h
  rcases hs.cases hn b with ⟨l, h⟩ | ⟨t2, i2, k2, j2, x2, hm2, hn2, h2, -⟩ <;> rw [hb] at * <;> try cases h
  cases h1; cases h2
  exact hinj (by rw [hn1, hn2, hj j1 j2 hm1 hm2])

/-- A thread's access, with its position and kind. -/
theorem Sep.acc {e : E} (hm : X.IsMemOp e) (hi : ¬X.IsInit e) : ∃ t i k j fp a,
    (i, k, j, Ev.acc ⟨fp, a⟩) ∈ positions (runs t) ∧ X.ev e = .own t (t, i) k (.acc ⟨fp, a⟩) ∧
      (∀ l ∈ fp, l.ByteAt none) ∧ ((∃ v, a = .read .weak .ret v) ∨ (∃ v, a = .nc v) ∨ ∃ n, a = .write .weak n) := by
  obtain ⟨name, -, -, hn, -⟩ := hx
  rcases hs.cases hn e with ⟨l, h⟩ | ⟨t, i, k, j, x, hm', -, h, hsx⟩
  · exact absurd ⟨_, _, h⟩ hi
  · rcases hsx with rfl | ⟨fp, hfp, ⟨v, rfl⟩ | ⟨v, rfl⟩ | ⟨n, rfl⟩⟩
    · simp [Exec.IsMemOp, Exec.Reads, Exec.Writes, Exec.acc?, h] at hm
    all_goals exact ⟨t, i, k, j, fp, _, hm', h, hfp, by simp⟩

/-- A non-initial write is a weak store of its thread's own bytes. -/
theorem Sep.write {w : E} (hw : X.Writes w) (hi : ¬X.IsInit w) : ∃ t i k j fp n,
    (i, k, j, Ev.acc ⟨fp, .write .weak n⟩) ∈ positions (runs t) ∧ X.ev w = .own t (t, i) k (.acc ⟨fp, .write .weak n⟩) ∧
      ∀ l ∈ fp, own t l := by
  obtain ⟨t, i, k, j, fp, a, hm, h, -, ⟨v, rfl⟩ | ⟨v, rfl⟩ | ⟨n, rfl⟩⟩ := Sep.acc hx hs (.inr hw) hi
  · simp [Exec.Writes, Exec.acc?, h, Op.writes] at hw
  · simp [Exec.Writes, Exec.acc?, h, Op.writes] at hw
  · exact ⟨t, i, k, j, fp, n, hm, h, hs.wr t i k j fp _ hm rfl⟩

/-- An initial value is the launch's. -/
theorem Sep.init {w : E} {l : Loc} {v : Val} (h : X.ev w = .init l v) : v = ℓ.init d l :=
  init_val hx (no_unit_of hs.units) h

/-- A write's value: a store's number. -/
theorem Sep.wv_num {w : E} (hw : X.Writes w) (hi : ¬X.IsInit w) : ∃ n, X.wv w = .num n := by
  obtain ⟨t, i, k, j, fp, n, -, h, -⟩ := Sep.write hx hs hw hi
  exact ⟨n, by simp [Exec.wv, h, Exec.acc?]⟩

/-- A location some event touches is grid-wide. -/
theorem Sep.byte {e : E} {l : Loc} (hm : X.IsMemOp e) (hi : ¬X.IsInit e) (hl : X.In e l) : l.ByteAt none := by
  obtain ⟨t, i, k, j, fp, a, -, h, hfp, -⟩ := Sep.acc hx hs hm hi
  exact hfp l (by simpa [Exec.In, Exec.fp, Ev.fp, h] using hl)

variable (hadm : X.Admitted)
include hadm

/-- Every byte a read reads is written as a number or a grid-wide byte's initial value, never an object's state. -/
theorem Sep.src_obj {w r : E} {l : Loc} (hrf : X.rf w l r) : (X.wv w).obj = false := by
  by_cases hi : X.IsInit w
  · obtain ⟨l', v, h⟩ := hi
    obtain ⟨-, hr, hwl, hrl⟩ := hadm.wf.rf_wf w l r hrf
    have hl : l = l' := by simpa [Exec.In, Exec.fp, Ev.fp, h] using hwl
    subst hl
    have hri : ¬X.IsInit r := fun ⟨_, _, h'⟩ => by simp [Exec.Reads, Exec.acc?, h'] at hr
    have hb := Sep.byte hx hs (.inl hr) hri hrl
    simp only [Exec.wv, h, Sep.init hx hs h, KLaunch.init_byte_obj ℓ d hb, Exec.acc?]
  · obtain ⟨n, h⟩ := Sep.wv_num hx hs (hadm.wf.rf_wf w l r hrf).1 hi
    rw [h]; rfl

omit hadm in
/-- **No race**. Two conflicting accesses belong to the owner. Distinct stages follow program order,
and distinct accesses of a stage are apart. -/
theorem Sep.not_race (hread : ∀ t o l, read t o l → ro l ∨ own t l) : ¬X.Race := by
  have hx' := hx
  obtain ⟨-, -, -, -, hro, -⟩ := hx'
  rintro ⟨l, a, b, hw, mb, ia, ib, la, lb, hu, hat, hab, hba, -⟩
  have hne := Exec.ne_of_conflict ia hu hat
  obtain ⟨ta, i, k, j, fp, x, hpa, ha, -, -⟩ := Sep.acc hx hs (.inr hw) ia
  obtain ⟨tb, i', k', j', fp', y, hpb, hb, -, -⟩ := Sep.acc hx hs mb ib
  have hla : l ∈ fp := by simpa [Exec.In, Exec.fp, Ev.fp, ha] using la
  have hlb : l ∈ fp' := by simpa [Exec.In, Exec.fp, Ev.fp, hb] using lb
  have hoa := hs.wr ta i k j fp x hpa (by simpa [Exec.Writes, Exec.acc?, ha] using hw) l hla
  have hob : own tb l := by
    rcases mb with hy | hy
    · have hr : y.reads := by simpa [Exec.Reads, Exec.acc?, hb] using hy
      exact (hread tb y l (hs.rd tb i' k' j' fp' y hpb hr l hlb)).resolve_left (hs.own_ro ta l hoa)
    exact hs.wr tb i' k' j' fp' y hpb (by simpa [Exec.Writes, Exec.acc?, hb] using hy) l hlb
  obtain rfl := hs.disj ta tb l hoa hob
  rcases lt_trichotomy i i' with h | rfl | h
  · exact hab (cause_of_po hro ha hb (.inl h))
  · rcases lt_trichotomy k k' with h | rfl | h
    · exact hab (cause_of_po hro ha hb (.inr ⟨rfl, h⟩))
    · by_cases hjj : j = j'
      · subst hjj
        obtain ⟨rfl, rfl⟩ : fp = fp' ∧ x = y := by
          have h2 := ownAt_of_mem hpb
          rw [ownAt_of_mem hpa] at h2; cases h2; exact ⟨rfl, rfl⟩
        exact hne (Sep.eq_of_pos hx hs ha hb fun j1 j2 h1 h2 => by
          by_contra hne'
          exact hs.apart ta i k j1 j2 _ _ h1 h2 hne' l (by simpa [Ev.fp] using hla) (by simpa [Ev.fp] using hla))
      · exact hs.apart ta i k j j' _ _ hpa hpb hjj l (by simpa [Ev.fp] using hla) (by simpa [Ev.fp] using hlb)
    · exact hba (cause_of_po hro hb ha (.inr ⟨rfl, h⟩))
  · exact hba (cause_of_po hro hb ha (.inl h))

/-- **No fault and no hang**. Each read sees initialized bytes, read-only or its own. `Op.readOp`
excludes `ld.global.nc` on owned bytes, as even a store by the reader would fault (`Exec.NcWritten`). -/
theorem Sep.safe (hinit : ∀ l, ro l → ℓ.init d l ≠ .leftover)
    (hread : ∀ t o l, read t o l → ro l ∨ own t l ∧ o.readOp ∧ ℓ.init d l ≠ .leftover) :
    ¬X.Faulty ∧ ∀ D, ¬X.HangAt D := by
  have hx' := hx
  obtain ⟨name, hinj, -, hn, hro, -, -, hspace, -⟩ := hx'
  have hshape : ∀ e, (∃ l v, X.ev e = .init l v) ∨ (∃ t r k, X.ev e = .own t r k .exit) ∨
      ∃ t i k fp a, X.ev e = .own t (t, i) k (.acc ⟨fp, a⟩) ∧
        ((∃ v, a = .read .weak .ret v) ∨ (∃ v, a = .nc v) ∨ ∃ n, a = .write .weak n) := fun e => by
    rcases hs.cases hn e with ⟨l, h⟩ | ⟨t, i, k, j, x, -, -, h, hsx⟩
    · exact .inl ⟨_, _, h⟩
    · rcases hsx with rfl | ⟨fp, -, ⟨v, rfl⟩ | ⟨v, rfl⟩ | ⟨n, rfl⟩⟩
      · exact .inr (.inl ⟨_, _, _, h⟩)
      all_goals exact .inr (.inr ⟨t, i, k, fp, _, h, by simp⟩)
  refine ⟨?_, calm_not_hang hs.units (fun t i k j fp a hm => (hs.ev t i k j _ hm).blocks fp a rfl) hx⟩
  rintro ((hr | ⟨i, -, w', l, hrf, hwv⟩ | ⟨a', hmb, -⟩ | hinv | ⟨i, w', hnc, hww, hwi, hov⟩ |
      ⟨i₁, w', -, -, -, hu, -⟩) | ⟨y, l, remote | ⟨-, i₂, r₂, hu₂, -⟩, -⟩ | ⟨w, hwv, -⟩)
  · exact Sep.not_race hx hs (fun t o l h => (hread t o l h).imp_right And.left) hr
  · -- A read of leftover contents must come from an initial value.
    by_cases hwi : X.IsInit w'
    · obtain ⟨l', v, hw⟩ := hwi
      obtain ⟨-, hr, hwl, hrl⟩ := hadm.wf.rf_wf w' l i hrf
      have hl : l = l' := by simpa [Exec.In, Exec.fp, hw] using hwl
      subst hl
      obtain ⟨t, i', k, j, fp, a, hm, h, -, ha⟩ := Sep.acc hx hs (.inl hr) hr.not_init
      have hrl' : l ∈ fp := by simpa [Exec.In, Exec.fp, Ev.fp, h] using hrl
      have hra : a.reads := by simpa [Exec.Reads, Exec.acc?, h] using hr
      have hrd := hread t a l (hs.rd t i' k j fp a hm hra l hrl')
      have hini : ℓ.init d l ≠ .leftover := hrd.elim (hinit l) (fun h => h.2.2)
      apply hini
      rw [← Sep.init hx hs hw]; simpa [Exec.wv, hw, Exec.acc?] using hwv
    · obtain ⟨n, h⟩ := Sep.wv_num hx hs (hadm.wf.rf_wf w' l i hrf).1 hwi
      rw [h] at hwv; cases hwv
  · -- no mbarrier update
    rcases hshape a' with ⟨l', x, h⟩ | ⟨t, r, k, h⟩ | ⟨t, i, k, fp, a, h, ⟨v, rfl⟩ | ⟨v, rfl⟩ | ⟨n, rfl⟩⟩ <;>
      simp [Exec.mbUpdate, Exec.upd?, h, Exec.acc?] at hmb
  · rcases hinv with ⟨e', a', ha, hdef⟩ | ⟨w1, w2, hco, -, hob, hpw⟩ | ⟨w, l, hst, -⟩
    · -- every access is defined: a read of a number, a store
      rcases hshape e' with ⟨l', x, h⟩ | ⟨t, r, k, h⟩ | ⟨t, i, k, fp, a, h, ⟨v, rfl⟩ | ⟨v, rfl⟩ | ⟨n, rfl⟩⟩
      · simp [Exec.acc?, h] at ha
      · simp [Exec.acc?, h] at ha
      all_goals simp [Exec.acc?, h] at ha
      all_goals subst ha
      · have hr : X.Reads e' := by simp [Exec.Reads, Exec.acc?, h, Op.reads]
        have hi : ¬X.IsInit e' := Exec.not_init_own h
        obtain ⟨n, hv⟩ := (hadm.wf.rv_wf e' hr).number fun w l hrf => Sep.src_obj hx hs hadm hrf
        simp [Exec.rv, h, Op.rv?, Exec.acc?] at hv; subst hv
        simp [Op.defined, Val.obj] at hdef
      · have hr : X.Reads e' := by simp [Exec.Reads, Exec.acc?, h, Op.reads]
        have hi : ¬X.IsInit e' := Exec.not_init_own h
        obtain ⟨n, hv⟩ := (hadm.wf.rv_wf e' hr).number fun w l hrf => Sep.src_obj hx hs hadm hrf
        simp [Exec.rv, h, Op.rv?, Exec.acc?] at hv; subst hv
        simp [Op.defined, Val.obj] at hdef
      · simp [Op.defined] at hdef
    · -- no object is overwritten: a grid-wide byte's initial value is no object, a store writes a number
      obtain ⟨hw1, hw2, l, hl1, hl2⟩ := hadm.wf.co_wf w1 w2 hco
      by_cases hi1 : X.IsInit w1
      · obtain ⟨l1, x, h⟩ := hi1
        have hl : l = l1 := by simpa [Exec.In, Exec.fp, Ev.fp, h] using hl1
        subst hl
        by_cases hi2 : X.IsInit w2
        · obtain ⟨l2, x2, h2⟩ := hi2
          have hl : l = l2 := by simpa [Exec.In, Exec.fp, Ev.fp, h2] using hl2
          subst hl
          have key : ∀ f y, X.ev f = .init l y → name f = .init l := fun f y hf => by
            rcases Prog.name_cases hn (no_unit_of hs.units) f with ⟨l', hnm, h'⟩ | ⟨_, _, _, _, _, -, -, h'⟩
            · rw [hf] at h'; obtain ⟨rfl, -⟩ := Event.init.inj h'; exact hnm
            · rw [hf] at h'; cases h'
          have : w1 = w2 := hinj ((key w1 x h).trans (key w2 x2 h2).symm)
          subst this; exact hadm.wf.co_irrefl _ hco
        · have hb := Sep.byte hx hs (.inr hw2) hi2 hl2
          simp only [Exec.wv, h, Sep.init hx hs h, KLaunch.init_byte_obj ℓ d hb, Exec.acc?] at hob; cases hob
      · obtain ⟨n, h⟩ := Sep.wv_num hx hs hw1 hi1
        rw [h] at hob; cases hob
    · -- no event is strong
      rcases hshape w with ⟨_, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, _, _, _, h, ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩⟩ <;>
        simp [Exec.strong, Exec.scope?, h, Op.scope?, Exec.acc?] at hst
  · -- `ld.global.nc` reads only read-only bytes, a store writes only its owner's
    obtain ⟨t, r, k, fp, v, hi'⟩ := hnc
    obtain ⟨ti, ii, ki, ji, fpi, ai, hmi, hei, -, -⟩ := Sep.acc hx hs (.inl (by simp [Exec.Reads, Exec.acc?, hi', Op.reads]))
      (Exec.not_init_own hi')
    obtain ⟨tw, iw, kw, jw, fpw, nw, -, hew, hown⟩ := Sep.write hx hs hww hwi
    obtain ⟨l, hl1, hl2⟩ := hov
    have ⟨hra, hnc⟩ : ai.reads ∧ ¬ai.readOp := by rw [hei] at hi'; cases hi'; exact ⟨rfl, Bool.false_ne_true⟩
    have hrd := hs.rd ti ii ki ji fpi ai hmi hra l (by simpa [Exec.In, Exec.fp, Ev.fp, hei] using hl2)
    exact hs.own_ro tw l (hown l (by simpa [Exec.In, Exec.fp, Ev.fp, hew] using hl1))
      ((hread ti ai l hrd).resolve_right fun h => hnc h.2.1)
  · rcases hshape w' with ⟨_, _, h'⟩ | ⟨_, _, _, h'⟩ | ⟨_, _, _, _, _, h', _⟩ <;> simp [Exec.issueOf, h'] at hu
  · -- every access is of grid-wide bytes, none shared
    have hb := Sep.byte hx hs remote.1 remote.not_init remote.2.1
    have hsh := remote.2.2.1
    rw [hspace] at hsh
    rcases d.V.spaceOf_gridByte hb with h | h <;> simp [KLaunch.prog, h] at hsh
  · rcases hshape y with ⟨_, _, h'⟩ | ⟨_, _, _, h'⟩ | ⟨_, _, _, _, _, h', _⟩ <;> simp [Exec.issueOf, h'] at hu₂
  · -- nothing is held: no initial value is, a store writes a number
    by_cases hi : X.IsInit w
    · obtain ⟨l, x, h⟩ := hi
      simp only [Exec.wv, h, Sep.init hx hs h, Exec.acc?] at hwv
      exact Bool.false_ne_true ((KLaunch.init_owed ℓ d _).symm.trans hwv)
    · obtain ⟨n, h⟩ := Sep.wv_num hx hs (Exec.writes_of_owed hwv) hi
      rw [h] at hwv; cases hwv

end Exec

/-! ## Calm code and the program's safety -/

/-- **A read of bytes no write names reads only initial values**, in an admitted execution of runs whose writes all
name bytes `W` holds of. -/
theorem rf_init {runs : Fin ℓ.nctas × Fin ℓ.nthreads → List (StepOut Loc)} (hx : (ℓ.prog d).Executes runs X)
    (hadm : X.Admitted) (W : Loc → Prop) (hu : ∀ t, ∀ r ∈ runs t, r.unit = [])
    (hw : ∀ t i k j fp (o : Op Empty .thread), (i, k, j, .acc ⟨fp, o⟩) ∈ positions (runs t) → o.writes → ∀ l ∈ fp, W l)
    {r : E} (hr : ∀ l, X.In r l → ¬W l) : ∀ w l, X.rf w l r → X.IsInit w := by
  intro w l hrf
  by_contra hi
  obtain ⟨hww, -, hwl, hrl⟩ := hadm.wf.rf_wf w l r hrf
  obtain ⟨name, -, -, hn, -⟩ := hx
  rcases Prog.event_cases hn (no_unit_of hu) w with ⟨l', -, h⟩ | ⟨t, i, k, j, x, hm, -, h⟩
  · exact hi ⟨_, _, h⟩
  · cases x with
    | acc a =>
      obtain ⟨fp, o⟩ := a
      exact hr l hrl (hw t i k j fp o hm (by simpa [Exec.Writes, Exec.acc?, h] using hww) l
        (by simpa [Exec.In, Exec.fp, Ev.fp, h] using hwl))
    | _ => simp [Exec.Writes, Exec.acc?, h] at hww

/-- **An `ld.global.nc` read of bytes from their initial values returns their number**, as a weak load does
(`load_of_inits`): where every byte it reads is from an initial value and the launch's initial values of its bytes
are `a`'s, the number it reads agrees with `a` on its width. -/
theorem nc_of_inits {runs : Fin ℓ.nctas × Fin ℓ.nthreads → List (StepOut Loc)} (hx : (ℓ.prog d).ExecutesUpTo runs X)
    (h : X.Admitted) {r : E} {t : Fin ℓ.nctas × Fin ℓ.nthreads} {i k : Nat} {fp : List Loc} {v : Val} {a : Nat}
    (hr : X.ev r = .own t (t, i) k (.acc ⟨fp, .nc v⟩))
    (hinit : ∀ j l, fp[j]? = some l → ℓ.init d l = .num (a / 256 ^ j % 256)) (honly : ∀ w l, X.rf w l r → X.IsInit w) :
    ∃ y, v = .num y ∧ y % 256 ^ fp.length = a % 256 ^ fp.length := by
  obtain ⟨y, hy1, hy2⟩ := rv_of_inits h (by simp [Exec.Reads, Exec.acc?, hr, Op.reads])
    (fp := fp) (by simp [Exec.fp, hr, Ev.fp]) a honly
    (fun j l v w hl hw => by rw [hx.initial_value hw]; exact hinit j l hl)
    (fun l hl => by obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hl; rw [hx.space]; exact init_num_bits ℓ d (hinit j l hj))
  exact ⟨y, by simpa [Exec.rv, hr, Op.rv?, Exec.acc?] using hy1, hy2⟩

/-! ## An access's bytes, and unaliased windows -/

/-- An access's bytes, by index: byte `j` its address's `j`th. -/
theorem Env.bytes_get {R L : Type} {env : Env R L} {sp : Win} {al k n : Nat} {ls : List L}
    (h : env.bytes sp al k n = some ls) : ls.length = k ∧ ∀ j l, ls[j]? = some l → env.locate sp 1 (n + j) = some l := by
  simp only [Env.bytes, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨_, -, h⟩ := h
  obtain ⟨hlen, hget⟩ := mapM_getElem? h
  refine ⟨by simpa using hlen, fun j l hl => ?_⟩
  rw [← hget j] at hl
  rcases hj : (List.range k)[j]? with _ | j' <;> rw [hj] at hl
  · cases hl
  · obtain ⟨hj', rfl⟩ := List.getElem?_eq_some_iff.1 hj
    simpa using hl

/-- An access's bytes, by element: element `i`'s byte `j` its address's `n + i·k + j`. -/
theorem Env.elems_get {R L : Type} {env : Env R L} {sp : Win} {k m n : Nat} {lss : List (List L)}
    (h : env.elems sp k m n = some lss) {i : Nat} {ls : List L} (hi : lss[i]? = some ls) {l : L} (hl : l ∈ ls) :
    i < m ∧ ∃ j < k, env.locate sp 1 (n + i * k + j) = some l := by
  simp only [Env.elems, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨_, -, h⟩ := h
  obtain ⟨hlen, hget⟩ := mapM_getElem? h
  have him : i < m := by simpa [hlen] using (List.getElem?_eq_some_iff.1 hi).1
  rw [← hget i, List.getElem?_range him, Option.bind_some] at hi
  obtain ⟨j, hj, hj'⟩ := mapM_mem hi l hl
  exact ⟨him, j, List.mem_range.1 hj, hj'⟩

/-- An access's byte is its address's, at an element `i < m` and a byte `j < k` of it. -/
theorem Env.elems_loc {R L : Type} {env : Env R L} {sp : Win} {k m n : Nat} {lss : List (List L)}
    (h : env.elems sp k m n = some lss) {ls : List L} (hls : ls ∈ lss) {l : L} (hl : l ∈ ls) :
    ∃ i < m, ∃ j < k, env.locate sp 1 (n + i * k + j) = some l := by
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hls
  exact ⟨i, Env.elems_get h hi hl⟩

/-- **An unaliased window**: each byte it reaches is grid-wide, reached from one address. -/
def Env.Unaliased {R : Type} (env : Env R Loc) (sp : Win) : Prop :=
  ∀ m l, env.locate sp 1 m = some l → l.ByteAt none ∧ ∀ m', env.locate sp 1 m' = some l → m' = m

/-- **An unaliased window's access**: its elements' bytes grid-wide, two elements' apart. -/
theorem Env.Unaliased.elems {R : Type} {env : Env R Loc} {sp : Win} (hp : env.Unaliased sp) {k m n : Nat}
    {lss : List (List Loc)} (h : env.elems sp k m n = some lss) :
    (∀ ls ∈ lss, ∀ l ∈ ls, l.ByteAt none) ∧
      ∀ (i i' : Nat) (ls ls' : List Loc), lss[i]? = some ls → lss[i']? = some ls' → i ≠ i' → ∀ l ∈ ls, l ∉ ls' := by
  refine ⟨fun ls hls l hl => ?_, fun i i' ls ls' hi hi' hne l hl hl' => ?_⟩
  · obtain ⟨i, -, j, -, hj⟩ := Env.elems_loc h hls hl
    exact (hp _ _ hj).1
  · obtain ⟨-, j, hj, e⟩ := Env.elems_get h hi hl
    obtain ⟨-, j', hj', e'⟩ := Env.elems_get h hi' hl'
    have he := (hp _ _ e).2 _ e'
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · have := Nat.mul_le_mul_right k (Nat.succ_le_of_lt hlt); rw [Nat.succ_mul] at this; omega
    · have := Nat.mul_le_mul_right k (Nat.succ_le_of_lt hlt); rw [Nat.succ_mul] at this; omega

/-- **Two events of one record and stage**: where a run holds them. -/
theorem positions_pair {L : Type} {rs : List (StepOut L)} {i k j j' : Nat} {x y : Ev L}
    (hp : (i, k, j, x) ∈ positions rs) (hq : (i, k, j', y) ∈ positions rs) :
    ∃ r st, rs[i]? = some r ∧ r.own[k]? = some st ∧ st[j]? = some x ∧ st[j']? = some y := by
  simp only [positions, posFrom, List.mem_flatMap, List.mem_map, Prod.exists, Prod.mk.injEq] at hp hq
  obtain ⟨r, i1, hr, st, k1, hst, x', j1, hx', rfl, rfl, rfl, rfl⟩ := hp
  obtain ⟨r', i2, hr', st', k2, hst', y', j2, hy', rfl, rfl, rfl, rfl⟩ := hq
  simp only [List.mem_zipIdx_iff_getElem?] at hr hst hx' hr' hst' hy'
  rw [hr] at hr'; cases hr'
  rw [hst] at hst'; cases hst'
  exact ⟨r, st, hr, hst, hx', hy'⟩

/-- A stage of accesses, element `j`'s naming element `j`'s bytes, over an unaliased window's elements: each
`Ev.Sep`, two apart. -/
theorem stage_sep {α : Type} {lss : List (List Loc)} {ys : List α} {g : List Loc × α → Ev Loc}
    (hp : (∀ ls ∈ lss, ∀ l ∈ ls, l.ByteAt none) ∧
      ∀ (i i' : Nat) (ls ls' : List Loc), lss[i]? = some ls → lss[i']? = some ls' → i ≠ i' → ∀ l ∈ ls, l ∉ ls')
    (hg : ∀ p, (∀ l ∈ p.1, l.ByteAt none) → (g p).Sep ∧ (g p).fp = p.1) :
    (∀ x ∈ (lss.zip ys).map g, x.Sep) ∧ ∀ (j j' : Nat) (x y : Ev Loc), ((lss.zip ys).map g)[j]? = some x →
      ((lss.zip ys).map g)[j']? = some y → j ≠ j' → ∀ l ∈ x.fp, l ∉ y.fp := by
  refine ⟨fun x hx => ?_, fun j j' x y hx hy hne => ?_⟩
  · obtain ⟨p, hpz, rfl⟩ := List.mem_map.1 hx
    exact (hg p (hp.1 _ (List.of_mem_zip hpz).1)).1
  · simp only [List.getElem?_map, Option.map_eq_some_iff] at hx hy
    obtain ⟨⟨ls, a⟩, hpj, rfl⟩ := hx
    obtain ⟨⟨ls', b⟩, hpj', rfl⟩ := hy
    rw [List.getElem?_zip_eq_some] at hpj hpj'
    have h1 := hg (ls, a) (hp.1 _ (List.mem_of_getElem? hpj.1))
    have h2 := hg (ls', b) (hp.1 _ (List.mem_of_getElem? hpj'.1))
    rw [h1.2, h2.2]
    exact hp.2 j j' ls ls' hpj.1 hpj'.1 hne

section Calm

variable {R : Type} [DecidableEq R]

/-- An instruction whose step starts no unit and blocks on nothing: a weak load, an `ld.global.nc` read, a weak store,
an ALU or approximate computation, a branch, an exit. -/
def Instr.calm : Instr R → Bool
  | .ld .weak .. | .ldNc .. | .st .weak .. | .alu .. | .approx .. | .bra _ | .exit => true
  | _ => false

/-- A record that starts no unit and holds no blocking access. -/
def StepOut.Calm (r : StepOut Loc) : Prop :=
  r.unit = [] ∧ ∀ st ∈ r.own, ∀ x ∈ st, ∀ fp (a : Op Empty .thread), x = .acc ⟨fp, a⟩ → a.blocks = false

/-- A step of calm code either emits nothing or executes a load, store or exit. All register computations,
including approximate arithmetic, fall in the first case regardless of their operands or choice of result. -/
theorem Valid.calm_cases {env : Env R Loc} {s s' : TState R} {r : StepOut Loc}
    (hv : Valid env s r s') (hc : ∀ gi ∈ env.code, gi.2.calm = true) :
    r = ⟨[], []⟩ ∨ ∃ g i c, (g, i) ∈ env.code ∧ Instr.step env s i c = some (r, s') ∧
      ((∃ sp k ds a, i = .ld .weak sp k ds a) ∨ (∃ k ds a, i = .ldNc k ds a) ∨
       (∃ sp k a xs, i = .st .weak sp k a xs) ∨ i = .exit) := by
  by_cases silent : r = ⟨[], []⟩
  · exact .inl silent
  unfold Valid at hv
  split at hv
  · rename_i g i hgi
    rcases post_of_step hv with ⟨-, c, h⟩ | ⟨-, h, -⟩
    · have hi : i.calm = true := hc (g, i) (List.mem_of_getElem? hgi)
      refine .inr ⟨g, i, c, List.mem_of_getElem? hgi, h, ?_⟩
      unfold Instr.calm at hi
      split at hi <;> first | contradiction | simp
      all_goals
        simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
          Option.some.injEq, Prod.mk.injEq] at h
        casesm* (∃ _, _), (_ ∧ _)
        subst_vars
        exact silent rfl
    · exact (silent h).elim
  · exact hv.elim

/-- **A calm instruction's step is calm**, whatever its line's guard. -/
theorem valid_calm {env : Env R Loc} {s s' : TState R} {r : StepOut Loc}
    (hc : ∀ gi ∈ env.code, gi.2.calm = true) (hv : Valid env s r s') : r.Calm := by
  rcases hv.calm_cases hc with rfl | ⟨g, i, ch, hgi, h, hi⟩
  · simp [StepOut.Calm]
  rcases hi with ⟨sp, k, ds, a, rfl⟩ | ⟨k, ds, a, rfl⟩ | ⟨sp, k, a, xs, rfl⟩ | rfl
  all_goals
    simp only [Instr.step, loadStep, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq, Prod.mk.injEq] at h
    casesm* (∃ _, _), (_ ∧ _)
    subst_vars
    refine ⟨rfl, ?_⟩
    simp only [List.mem_singleton, forall_eq, List.mem_map]
  all_goals try (intro fp a h; cases h; done)
  all_goals
    rintro x hx fp a rfl
    obtain ⟨⟨_, _⟩, -, h⟩ := hx; cases h; rfl

/-- Every record of a run of calm code is calm, past failed lines too (`Prog.Later`). -/
theorem run_calm {env : Env R Loc} (hc : ∀ gi ∈ env.code, gi.2.calm = true) {s : TState R} {rs : List (StepOut Loc)}
    (h : Prog.Later env s rs) : ∀ r ∈ rs, r.Calm := by
  obtain ⟨z, h⟩ := h
  induction rs generalizing s with
  | nil => simp
  | cons r0 rs ih =>
    obtain ⟨v, hv, h⟩ := h
    rintro r (_ | ⟨_, hr⟩)
    · rcases hv with hv | ⟨-, rfl, -⟩
      · exact valid_calm hc hv
      · simp [StepOut.Calm]
    · exact ih h r hr

/-- **A calm step's writes are a store's**, at bytes its window names. -/
theorem valid_write {env : Env R Loc} {s s' : TState R} {r : StepOut Loc}
    (hc : ∀ gi ∈ env.code, gi.2.calm = true) (hv : Valid env s r s') {st : List (Ev Loc)} (hst : st ∈ r.own)
    {fp : List Loc} {o : Op Empty .thread} (hx : Ev.acc ⟨fp, o⟩ ∈ st) (ho : o.writes) :
    ∃ g sp k a xs, (g, Instr.st .weak sp k a xs) ∈ env.code ∧ ∀ l ∈ fp, ∃ m, env.locate sp 1 m = some l := by
  rcases hv.calm_cases hc with rfl | ⟨g, i, ch, hgi, h, hi⟩
  · simp at hst
  rcases hi with ⟨sp, k, ds, a, rfl⟩ | ⟨k, ds, a, rfl⟩ | ⟨sp, k, a, xs, rfl⟩ | rfl
  all_goals
    simp only [Instr.step, loadStep, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq, Prod.mk.injEq] at h
    casesm* (∃ _, _), (_ ∧ _)
    subst_vars
    simp only [List.mem_singleton] at hst
  all_goals subst hst
  all_goals try (simp at hx; done)
  all_goals try (obtain ⟨⟨_, _, _⟩, -, hx⟩ := List.mem_map.1 hx; cases hx; simp [Op.writes] at ho; done)
  obtain ⟨⟨l, x⟩, hlx, hx⟩ := List.mem_map.1 hx
  cases hx
  refine ⟨g, sp, k, a, xs, hgi, fun l' hl' => ?_⟩
  have hls := ‹env.elems sp k xs.length _ = some _›
  simp only [Env.elems, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.guard_eq_some'] at hls
  obtain ⟨-, -, hls⟩ := hls
  obtain ⟨i, -, hi⟩ := mapM_mem hls _ (List.of_mem_zip hlx).1
  obtain ⟨j, -, hj⟩ := mapM_mem hi l' hl'
  exact ⟨_, hj⟩

/-- Every write of a run of calm code is a store's, at bytes its window names, past failed lines too
(`Prog.Later`). -/
theorem run_write {env : Env R Loc} (hc : ∀ gi ∈ env.code, gi.2.calm = true) {s : TState R} {rs : List (StepOut Loc)}
    (h : Prog.Later env s rs) : ∀ r ∈ rs, ∀ st ∈ r.own, ∀ fp (o : Op Empty .thread), Ev.acc ⟨fp, o⟩ ∈ st →
      o.writes → ∃ g sp k a xs, (g, Instr.st .weak sp k a xs) ∈ env.code ∧ ∀ l ∈ fp, ∃ m, env.locate sp 1 m = some l := by
  obtain ⟨z, h⟩ := h
  induction rs generalizing s with
  | nil => simp
  | cons r0 rs ih =>
    obtain ⟨v, hv, h⟩ := h
    rintro r (_ | ⟨_, hr⟩) st hst fp o hx ho
    · rcases hv with hv | ⟨-, rfl, -⟩
      · exact valid_write hc hv hst hx ho
      · simp at hst
    · exact ih h r hr st hst fp o hx ho

/-- A write at a position of a run of calm code is a store's, at bytes its window names, past failed lines too. -/
theorem pos_write {env : Env R Loc} (hc : ∀ gi ∈ env.code, gi.2.calm = true) {s rs} (g : Prog.Later env s rs)
    {i k j : Nat} {fp : List Loc} {o : Op Empty .thread} (hp : (i, k, j, .acc ⟨fp, o⟩) ∈ positions rs) (ho : o.writes) :
    ∃ g sp k a xs, (g, Instr.st .weak sp k a xs) ∈ env.code ∧ ∀ l ∈ fp, ∃ m, env.locate sp 1 m = some l := by
  simp only [positions, posFrom, List.mem_flatMap, List.mem_map, Prod.exists, Prod.mk.injEq] at hp
  obtain ⟨r, i', hr, st, k', hst, x', j', hx, -, -, -, rfl⟩ := hp
  simp only [List.mem_zipIdx_iff_getElem?] at hr hst hx
  exact run_write hc g r (List.mem_of_getElem? hr) st (List.mem_of_getElem? hst) fp o (List.mem_of_getElem? hx) ho

/-- **A calm step's weak reads are a `ld`'s**, at an element of the bytes its address names. -/
theorem valid_read {env : Env R Loc} {s s' : TState R} {r : StepOut Loc}
    (hc : ∀ gi ∈ env.code, gi.2.calm = true) (hv : Valid env s r s') {st : List (Ev Loc)} (hst : st ∈ r.own)
    {fp : List Loc} {v : Val} (hx : Ev.acc ⟨fp, .read .weak .ret v⟩ ∈ st) :
    ∃ g sp k ds a, (g, Instr.ld .weak sp k ds a) ∈ env.code ∧ ∃ lss, env.elems sp k ds.length (s.num env a) = some lss ∧
      fp ∈ lss := by
  rcases hv.calm_cases hc with rfl | ⟨g, i, ch, hgi, h, hi⟩
  · simp at hst
  rcases hi with ⟨sp, k, ds, a, rfl⟩ | ⟨k, ds, a, rfl⟩ | ⟨sp, k, a, xs, rfl⟩ | rfl
  all_goals
    simp only [Instr.step, loadStep, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq, Prod.mk.injEq] at h
    casesm* (∃ _, _), (_ ∧ _)
    subst_vars
    simp only [List.mem_singleton] at hst
  all_goals subst hst
  all_goals try (simp at hx; done)
  obtain ⟨⟨l, v', n⟩, hlv, hx⟩ := List.mem_map.1 hx
  cases hx
  have hw := ‹TState.val env s a = some _›
  refine ⟨g, sp, k, ds, a, hgi, _, ?_, (List.of_mem_zip hlv).1⟩
  rw [TState.num_of_val hw]
  exact ‹env.elems sp k ds.length _ = some _›

/-- A weak read at a position of a run of calm code is a `ld`'s, at an element of the bytes its address names. -/
theorem pos_read {env : Env R Loc} (hc : ∀ gi ∈ env.code, gi.2.calm = true) :
    ∀ {s rs s'}, Run env s rs s' → ∀ {i k j : Nat} {fp : List Loc} {v : Val},
      (i, k, j, .acc ⟨fp, .read .weak .ret v⟩) ∈ positions rs → ∃ g sp k ds a, (g, Instr.ld .weak sp k ds a) ∈ env.code ∧
        ∃ s lss, env.elems sp k ds.length (TState.num env s a) = some lss ∧ fp ∈ lss := by
  intro s rs s' g i k j fp v hp
  simp only [positions, posFrom, List.mem_flatMap, List.mem_map, Prod.exists, Prod.mk.injEq] at hp
  obtain ⟨r, i', hr, st, k', hst, x', j', hx, -, -, -, rfl⟩ := hp
  simp only [List.mem_zipIdx_iff_getElem?] at hr hst hx
  have hmem := List.mem_of_getElem? hr
  clear hr
  induction rs generalizing s with
  | nil => simp at hmem
  | cons r0 rs ih =>
    obtain ⟨s1, hv, g'⟩ := g
    rcases List.mem_cons.1 hmem with rfl | hm
    · obtain ⟨g0, sp, k0, ds, a, hc0, lss, he, hf⟩ := valid_read hc hv (List.mem_of_getElem? hst) (List.mem_of_getElem? hx)
      exact ⟨g0, sp, k0, ds, a, hc0, s, lss, he, hf⟩
    · exact ih g' hm

/-- A calm record's access at a position blocks on nothing. -/
theorem calm_pos {rs : List (StepOut Loc)} (h : ∀ r ∈ rs, r.Calm) {i k j : Nat} {fp : List Loc} {a : Op Empty .thread}
    (hp : (i, k, j, .acc ⟨fp, a⟩) ∈ positions rs) : a.blocks = false := by
  simp only [positions, posFrom, List.mem_flatMap, List.mem_map, Prod.exists, Prod.mk.injEq] at hp
  obtain ⟨r, i', hr, st, k', hst, x', j', hx, -, -, -, rfl⟩ := hp
  simp only [List.mem_zipIdx_iff_getElem?] at hr hst hx
  exact (h r (List.mem_of_getElem? hr)).2 st (List.mem_of_getElem? hst) _ (List.mem_of_getElem? hx) fp a rfl

/-- **A calm step over unaliased windows is separated**: each event of its record is `Ev.Sep`, two of one stage
apart. -/
theorem valid_sep {env : Env R Loc} (hc : ∀ gi ∈ env.code, gi.2.calm = true)
    (hld : ∀ g sp k ds a, (g, Instr.ld .weak sp k ds a) ∈ env.code → env.Unaliased sp)
    (hst : ∀ g sp k a xs, (g, Instr.st .weak sp k a xs) ∈ env.code → env.Unaliased sp)
    (hnc : env.Unaliased (.sp .global)) {s s' : TState R} {r : StepOut Loc} (hv : Valid env s r s') {st : List (Ev Loc)} (hs : st ∈ r.own) :
    (∀ x ∈ st, x.Sep) ∧ ∀ (j j' : Nat) (x y : Ev Loc), st[j]? = some x → st[j']? = some y → j ≠ j' → ∀ l ∈ x.fp, l ∉ y.fp := by
  rcases hv.calm_cases hc with rfl | ⟨g, i, ch, hgi, h, hi⟩
  · simp at hs
  rcases hi with ⟨sp, k, ds, a, rfl⟩ | ⟨k, ds, a, rfl⟩ | ⟨sp, k, a, xs, rfl⟩ | rfl
  all_goals
    simp only [Instr.step, loadStep, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq, Prod.mk.injEq] at h
    casesm* (∃ _, _), (_ ∧ _)
    subst_vars
    simp only [List.mem_singleton] at hs
  all_goals subst hs
  · exact stage_sep ((hld _ _ _ _ _ hgi).elems ‹_›)
      (by rintro ⟨l, v, n⟩ hb; exact ⟨.inr ⟨l, hb, .inl ⟨v, rfl⟩⟩, rfl⟩)
  · exact stage_sep (hnc.elems ‹_›) (by rintro ⟨l, v, n⟩ hb; exact ⟨.inr ⟨l, hb, .inr (.inl ⟨v, rfl⟩)⟩, rfl⟩)
  · exact stage_sep ((hst _ _ _ _ _ hgi).elems ‹_›)
      (by rintro ⟨l, n⟩ hb; exact ⟨.inr ⟨l, hb, .inr (.inr ⟨_, rfl⟩)⟩, rfl⟩)
  all_goals
    refine ⟨by simp [Ev.Sep], fun j j' x y hx hy hne => ?_⟩
    simp only [List.getElem?_cons, List.getElem?_nil] at hx hy
    split_ifs at hx hy; simp_all

/-- Every stage of a run of calm code over unaliased windows is separated. -/
theorem run_sep {env : Env R Loc} (hc : ∀ gi ∈ env.code, gi.2.calm = true)
    (hld : ∀ g sp k ds a, (g, Instr.ld .weak sp k ds a) ∈ env.code → env.Unaliased sp)
    (hst : ∀ g sp k a xs, (g, Instr.st .weak sp k a xs) ∈ env.code → env.Unaliased sp)
    (hnc : env.Unaliased (.sp .global)) : ∀ {s rs s'}, Run env s rs s' → ∀ r ∈ rs, ∀ st ∈ r.own,
      (∀ x ∈ st, x.Sep) ∧ ∀ (j j' : Nat) (x y : Ev Loc), st[j]? = some x → st[j']? = some y → j ≠ j' → ∀ l ∈ x.fp, l ∉ y.fp
  | _, [], _, _ => by simp
  | _, _ :: _, _, ⟨_, hv, g⟩ => by
    rintro r (_ | ⟨_, hr⟩) st hs
    · exact valid_sep hc hld hst hnc hv hs
    · exact run_sep hc hld hst hnc g r hr st hs

end Calm

/-- Calm code's issued records (`Prog.Later`, ordinary runs among them, `Prog.Runs.later`) start no unit. -/
theorem runs_units {runs : Fin ℓ.nctas × Fin ℓ.nthreads → List (StepOut Loc)} (hcalm : ∀ gi ∈ d.body, gi.2.calm = true)
    (hL : ∀ t, Prog.Later ((ℓ.prog d).env t) ((ℓ.prog d).env t).start (runs t)) : ∀ t, ∀ r ∈ runs t, r.unit = [] :=
  fun t r hr => (run_calm (env := (ℓ.prog d).env t) hcalm (hL t) r hr).1

/-- **The runs of calm code over unaliased windows are separated** (`run_sep`): each event `Ev.Sep`, two of one
record and stage apart (`Sep.ev`, `Sep.apart`). -/
theorem Runs.sep (hR : ∀ t, ∃ s, Run ((ℓ.prog d).env t) ((ℓ.prog d).env t).start (runs t) s) (hc : ∀ gi ∈ d.body, gi.2.calm = true)
    (hld : ∀ (t : Fin ℓ.nctas × Fin ℓ.nthreads) g sp k ds a, (g, Instr.ld .weak sp k ds a) ∈ d.body →
      (ℓ.env d t.1 t.2).Unaliased sp)
    (hst : ∀ (t : Fin ℓ.nctas × Fin ℓ.nthreads) g sp k a xs, (g, Instr.st .weak sp k a xs) ∈ d.body →
      (ℓ.env d t.1 t.2).Unaliased sp)
    (hnc : ∀ (t : Fin ℓ.nctas × Fin ℓ.nthreads), (ℓ.env d t.1 t.2).Unaliased (.sp .global)) :
    (∀ t i k j x, (i, k, j, x) ∈ positions (runs t) → x.Sep) ∧
      ∀ t i k j j' x y, (i, k, j, x) ∈ positions (runs t) → (i, k, j', y) ∈ positions (runs t) → j ≠ j' →
        ∀ l ∈ x.fp, l ∉ y.fp := by
  have h : ∀ t i k j j' x y, (i, k, j, x) ∈ positions (runs t) → (i, k, j', y) ∈ positions (runs t) →
      x.Sep ∧ (j ≠ j' → ∀ l ∈ x.fp, l ∉ y.fp) := by
    intro t i k j j' x y hp hq
    obtain ⟨s, g⟩ := hR t
    have hcode := (ℓ.kenv d t.1 t.2).code
    obtain ⟨r, st, hr, hs, hx, hy⟩ := positions_pair hp hq
    have := run_sep (hcode ▸ hc) (fun g sp k ds a h => hld t g sp k ds a (hcode ▸ h))
      (fun g sp k a xs h => hst t g sp k a xs (hcode ▸ h)) (hnc t) g r (List.mem_of_getElem? hr) st
      (List.mem_of_getElem? hs)
    exact ⟨this.1 x (List.mem_of_getElem? hx), this.2 j j' x y hx hy⟩
  exact ⟨fun t i k j x hp => (h t i k j j x x hp hp).1, fun t i k j j' x y hp hq => (h t i k j j' x y hp hq).2⟩

/-! ## A thread's records, each given those before it -/

section Given

variable {L : Type} {P : List (StepOut L) → StepOut L → Prop} {rs : List (StepOut L)}

/-- **Every record meets `P` given those before it**: a thread's records summarized one at a time. -/
def EachGiven (P : List (StepOut L) → StepOut L → Prop) (rs : List (StepOut L)) : Prop :=
  ∀ i (h : i < rs.length), P (rs.take i) rs[i]

theorem EachGiven.nil : EachGiven P [] := fun _ h => absurd h (by simp)

@[simp] theorem EachGiven.snoc {r : StepOut L} : EachGiven P (rs ++ [r]) ↔ EachGiven P rs ∧ P rs r := by
  constructor
  · intro h
    refine ⟨fun i hi => ?_, ?_⟩
    · have := h i (by simp; omega)
      rwa [List.take_append_of_le_length hi.le, List.getElem_append_left hi] at this
    · simpa using h rs.length (by simp)
  · rintro ⟨h1, h2⟩ i hi
    simp only [List.length_append, List.length_singleton] at hi
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
    · rw [List.take_append_of_le_length hi.le, List.getElem_append_left hi]; exact h1 i hi
    · simpa using h2

/-- **An event at a position**: its record meets `P` given records before it, the event its stage's `j`th. -/
theorem EachGiven.pos (h : EachGiven P rs) {i k j : Nat} {x : Ev L} (hp : (i, k, j, x) ∈ positions rs) :
    ∃ pre r st, (∀ r' ∈ pre, r' ∈ rs) ∧ P pre r ∧ r.own[k]? = some st ∧ st[j]? = some x := by
  obtain ⟨r, st, hr, hst, hx, -⟩ := positions_pair hp hp
  obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem (List.mem_of_getElem? hr)
  exact ⟨_, _, _, fun _ h => List.mem_of_mem_take h, h _ hn, hst, hx⟩

end Given

/-- **A launch whose threads share no data they write is safe**: where its code is calm (`Instr.calm`: so no run of
its threads starts a unit or blocks, and none hangs), each read is of initialized read-only or owned bytes, and every
admitted execution of the records its threads issue (`Prog.Later`: runs from their starts, then effects past failed
lines) has every prefix of runs separated (`Sep`), within `n` steps each, none stuck. Ordinary runs are the records
with nothing past a failure. -/
theorem Sep.prog_safe (own : Fin ℓ.nctas × Fin ℓ.nthreads → Loc → Prop) (ro : Loc → Prop) (n : Nat)
    (hcalm : ∀ gi ∈ d.body, gi.2.calm = true) (hinit : ∀ l, ro l → ℓ.init d l ≠ .leftover)
    (hsep : ∀ runs issued, (∀ t, ∃ s, Run ((ℓ.prog d).env t) ((ℓ.prog d).env t).start (runs t) s) →
      (∀ t, Prog.Later ((ℓ.prog d).env t) ((ℓ.prog d).env t).start (issued t)) → (∀ t, runs t <+: issued t) →
      (ℓ.prog d).Met issued → (ℓ.prog d).Scheduled issued →
      ∀ (E : Type) (X : Exec (ids (Fin ℓ.nctas × Fin ℓ.nthreads) Nat Nat Loc) E), (ℓ.prog d).Executes issued X →
        X.Admitted → Sep runs own ro read ∧ (∀ t, (runs t).length ≤ n) ∧ ¬(ℓ.prog d).Stuck runs)
    (hread : ∀ t o l, read t o l → ro l ∨ own t l ∧ o.readOp ∧ ℓ.init d l ≠ .leftover := by
      exact fun _ _ _ h => .inl h) :
    (ℓ.prog d).Safe := by
  have ordinary : ∀ runs, (ℓ.prog d).Runs runs → ∀ (E : Type) (X : Exec (ids (Fin ℓ.nctas × Fin ℓ.nthreads) Nat Nat Loc) E),
      (ℓ.prog d).Executes runs X → X.Admitted → Sep runs own ro read ∧ (∀ t, (runs t).length ≤ n) :=
    fun runs hr E X hx hadm => (hsep runs runs hr.1 hr.later (fun _ => List.prefix_refl _)
      hr.2.1 hr.2.2 E X hx hadm).imp_right (·.1)
  refine ⟨?_, ⟨n, fun runs hr E X hx hadm => ?_⟩, ?_⟩
  · intro h
    obtain ⟨runs, issued, hR, hL, hpre, hst, hm, hs, E, X, hx, hadm⟩ := h.issued
    exact (hsep runs issued hR hL hpre hm hs E X hx hadm).2.2 hst
  · obtain ⟨hs, hn⟩ := ordinary runs hr E X hx hadm
    have h := (Sep.safe hx hs hadm hinit hread).1
    exact ⟨hn, fun hw => h (.inl hw), fun _ => h⟩
  · rintro ⟨runs, hsched, E, X, D, _, hx, hh, hend⟩
    replace hh := hh.whole
    have hr := Prog.Runs.of_post hsched hend
    have hc : ∀ t, ∀ r ∈ runs t, r.Calm := fun t =>
      run_calm (env := (ℓ.prog d).env t) hcalm (hr.later t)
    exact calm_not_hang (fun t r hr => (hc t r hr).1) (fun t i k j fp a hm => calm_pos (hc t) hm) hx D hh

end Lachesis
