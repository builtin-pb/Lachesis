import Proofs.Kit.Param
import Proofs.Kit.Memory
import Proofs.Kit.Events
import Proofs.Kit.Launch
import Proofs.Kit.LemLast

/-!
# Kernel proofs: a launch whose one thread makes every access

Many toy kernels let one thread do the work: every record any thread emits is *plain* (`Rec.Plain`: no event, the
exit, or one weak load or store of global bytes), and every thread but `t0` emits no access (`Solo`). For the
admitted executions of such runs the memory model's whole verdict follows from the runs alone:
* `Solo.cases`: an event is an initial value, an exit, or an access of `t0` at a position of its runs;
* `Solo.safe`: no fault and no hang, where every byte a load reads starts as a number (a race, a remote shared access,
  an object's state read or overwritten, a phase window, `ld.global.nc` of written data and Tensor Memory held all
  need events such runs do not have; a leftover read needs a byte nothing initialized);
* `Solo.read`: a load no earlier store of `t0` overlaps reads every byte from its initial value, so it returns the
  number those bytes hold (`rv_of_inits`);
* `Solo.write`: a store no other store overlaps is the coherence-last write of its bytes and the only non-initial
  one there; every non-initial write is one of `t0`'s stores (`Solo.writes`).
A kernel's own proof then says which records its threads emit (its annotation) and what its loads and stores are.
-/

namespace Lachesis

open Lachesis.Front Lachesis.Exec

set_option linter.unusedSectionVars false

/-- An event a kernel without synchronization emits: its exit, or a weak load returning its value or a weak store, of
global bytes. -/
def Ev.Plain (x : Ev Loc) : Prop :=
  x = .exit ∨ ∃ fp, (∀ l ∈ fp, l.ByteAt none) ∧
    ((∃ v, x = .acc ⟨fp, .read .weak .ret v⟩) ∨ ∃ n, x = .acc ⟨fp, .write .weak n⟩)

/-- A record of such a kernel: no unit's work, and no event or one plain event. -/
def StepOut.Plain (r : StepOut Loc) : Prop := r.unit = [] ∧ (r.own = [] ∨ ∃ x, r.own = [[x]] ∧ x.Plain)

/-- A plain record's event, by its position. -/
theorem pos_plain {rs : List (StepOut Loc)} (h : ∀ r ∈ rs, r.Plain) {i k j : Nat} {x : Ev Loc}
    (hp : (i, k, j, x) ∈ positions rs) : k = 0 ∧ j = 0 ∧ x.Plain ∧ rs[i]? = some ⟨[[x]], []⟩ := by
  simp only [positions, posFrom, List.mem_flatMap, List.mem_map, Prod.exists, Prod.mk.injEq] at hp
  obtain ⟨r, i', hr, st, k', hst, x', j', hx, rfl, rfl, rfl, rfl⟩ := hp
  simp only [List.mem_zipIdx_iff_getElem?, zero_add] at hr hst hx
  obtain ⟨hu, ho | ⟨y, ho, hy⟩⟩ := h r (List.mem_of_getElem? hr)
  · rw [ho] at hst; simp at hst
  · rw [ho] at hst
    obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.1 hst
    simp at hk; subst hk
    obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.1 hx
    simp at hj; subst hj
    refine ⟨rfl, rfl, by simpa using hy, ?_⟩
    rw [hr]; cases r; simp_all

/-- A plain event is the exit, a load or a store. -/
theorem Ev.Plain.cases {x : Ev Loc} (h : x.Plain) : x = .exit ∨ ∃ fp a, x = .acc ⟨fp, a⟩ ∧
    (∀ l ∈ fp, l.ByteAt none) ∧ ((∃ v, a = .read .weak .ret v) ∨ ∃ n, a = .write .weak n) := by
  rcases h with rfl | ⟨fp, hfp, ⟨v, rfl⟩ | ⟨n, rfl⟩⟩
  · exact .inl rfl
  · exact .inr ⟨fp, _, rfl, hfp, .inl ⟨v, rfl⟩⟩
  · exact .inr ⟨fp, _, rfl, hfp, .inr ⟨n, rfl⟩⟩

/-- A launch's initial value of a byte is a number or leftover contents, never an object's state. -/
theorem KLaunch.init_byte_obj (ℓ : KLaunch) (d : KDecoded) {l : Loc} {p : Option (Nat × Option Nat)}
    (hb : l.ByteAt p) : (ℓ.init d l).obj = false := by
  cases l <;> simp only [Loc.ByteAt] at hb
  case byte v place b =>
    cases place <;> simp only [KLaunch.init, Loc.init]
    · repeat' split
      all_goals rfl
    · rfl
  case heap =>
    simp only [KLaunch.init, Loc.init]
    split <;> rfl

variable {ℓ : KLaunch} {d : KDecoded} {runs : Fin ℓ.nctas × Fin ℓ.nthreads → List (StepOut Loc)} {E : Type}
  {X : Exec (ids (Fin ℓ.nctas × Fin ℓ.nthreads) Nat Nat Loc) E} {t0 : Fin ℓ.nctas × Fin ℓ.nthreads}

/-- **Thread `t0` alone accesses memory**, every record plain. -/
structure Solo (runs : Fin ℓ.nctas × Fin ℓ.nthreads → List (StepOut Loc)) (t0 : Fin ℓ.nctas × Fin ℓ.nthreads) :
    Prop where
  plain : ∀ t, ∀ r ∈ runs t, r.Plain
  quiet : ∀ t, t ≠ t0 → ∀ r ∈ runs t, r.own = [] ∨ r.own = [[.exit]]

theorem Solo.units (hs : Solo runs t0) :
    ∀ (t : Fin ℓ.nctas × Fin ℓ.nthreads) (i : Nat) (r : StepOut Loc), (runs t)[i]? = some r → r.unit = [] :=
  no_unit_of fun t r hr => (hs.plain t r hr).1

/-- **What an event is**: an initial value, an exit, or an access of `t0` at a position of its runs. -/
theorem Solo.cases (hs : Solo runs t0) {name : E → Name (Fin ℓ.nctas × Fin ℓ.nthreads) Loc}
    (hn : ∀ e, (ℓ.prog d).evAt runs (name e) = some ((X.ev e).mapE name)) (e : E) :
    (∃ l, X.ev e = .init l (ℓ.init d l)) ∨ (∃ t r k, X.ev e = .own t r k .exit) ∨
      ∃ i fp a, (i, 0, 0, .acc ⟨fp, a⟩) ∈ positions (runs t0) ∧ name e = .own t0 i 0 0 ∧
        X.ev e = .own t0 (t0, i) 0 (.acc ⟨fp, a⟩) ∧ (∀ l ∈ fp, l.ByteAt none) ∧
        ((∃ v, a = .read .weak .ret v) ∨ ∃ n, a = .write .weak n) := by
  rcases Prog.event_cases hn hs.units e with ⟨l, -, h⟩ | ⟨t, i, k, j, x, hm, hnm, h⟩
  · exact .inl ⟨l, h⟩
  · obtain ⟨rfl, rfl, hx, hr⟩ := pos_plain (hs.plain t) hm
    rcases hx.cases with rfl | ⟨fp, a, rfl, hfp, ha⟩
    · exact .inr (.inl ⟨_, _, _, h⟩)
    · by_cases ht : t = t0
      · subst ht; exact .inr (.inr ⟨i, fp, a, hm, hnm, h, hfp, ha⟩)
      · rcases hs.quiet t ht _ (List.mem_of_getElem? hr) with h' | h' <;> simp at h'

section Exec

variable (hx : (ℓ.prog d).Executes runs X) (hs : Solo runs t0)
include hx hs

/-- Every access of the execution is `t0`'s, at a position of its runs. -/
theorem Solo.acc {e : E} (hm : X.IsMemOp e) (hi : ¬X.IsInit e) : ∃ i fp a, (i, 0, 0, .acc ⟨fp, a⟩) ∈ positions (runs t0) ∧
    X.ev e = .own t0 (t0, i) 0 (.acc ⟨fp, a⟩) ∧ (∀ l ∈ fp, l.ByteAt none) ∧
    ((∃ v, a = .read .weak .ret v) ∨ ∃ n, a = .write .weak n) := by
  obtain ⟨name, -, -, hn, -⟩ := hx
  rcases hs.cases hn e with ⟨l, h⟩ | ⟨t, r, k, h⟩ | ⟨i, fp, a, hm', -, h, hfp, ha⟩
  · exact absurd ⟨_, _, h⟩ hi
  · simp [Exec.IsMemOp, Exec.Reads, Exec.Writes, Exec.acc?, h] at hm
  · exact ⟨i, fp, a, hm', h, hfp, ha⟩

/-- **Every non-initial write is one of `t0`'s stores.** -/
theorem Solo.writes {w : E} (hw : X.Writes w) (hi : ¬X.IsInit w) : ∃ i fp n,
    (i, 0, 0, .acc ⟨fp, .write .weak n⟩) ∈ positions (runs t0) ∧ X.ev w = .own t0 (t0, i) 0 (.acc ⟨fp, .write .weak n⟩) :=
  by
  obtain ⟨i, fp, a, hm, h, -, ⟨v, rfl⟩ | ⟨n, rfl⟩⟩ := Solo.acc hx hs (.inr hw) hi
  · simp [Exec.Writes, Exec.acc?, h, Op.writes] at hw
  · exact ⟨i, fp, n, hm, h⟩

/-- Two events at one position of `t0`'s runs are one. -/
theorem Solo.eq_of_pos {a b : E} {i : Nat} {fp fp' : List Loc} {x y : Op Empty .thread}
    (ha : X.ev a = .own t0 (t0, i) 0 (.acc ⟨fp, x⟩)) (hb : X.ev b = .own t0 (t0, i) 0 (.acc ⟨fp', y⟩)) : a = b := by
  obtain ⟨name, hinj, -, hn, -⟩ := hx
  have pa : ∀ e fp x, X.ev e = .own t0 (t0, i) 0 (.acc ⟨fp, x⟩) → name e = .own t0 i 0 0 := fun e fp x he => by
    rcases hs.cases hn e with ⟨l, h⟩ | ⟨t, r, k, h⟩ | ⟨i', fp', a', -, hnm, h, -⟩ <;> rw [he] at h <;> cases h
    exact hnm
  exact hinj ((pa a fp x ha).trans (pa b fp' y hb).symm)

/-- The event at a position of `t0`'s runs. -/
theorem Solo.event {i : Nat} {x : Ev Loc} (hp : (i, 0, 0, x) ∈ positions (runs t0)) :
    ∃ e, X.ev e = .own t0 (t0, i) 0 x := by
  obtain ⟨name, -, hcov, hn, -⟩ := hx
  have hown : ownAt runs t0 i 0 0 = some x := by
    obtain ⟨-, -, -, h⟩ := pos_plain (hs.plain t0) hp; simp [ownAt, h]
  obtain ⟨e, he⟩ := hcov (.own t0 i 0 0) (by simp [Prog.evAt, hown])
  exact ⟨e, Prog.ev_own hn he hown⟩

/-- An initial value is the launch's. -/
theorem Solo.init {w : E} {l : Loc} {v : Val} (h : X.ev w = .init l v) : v = ℓ.init d l :=
  init_val hx hs.units h

variable (hadm : X.Admitted)
include hadm

/-- A write's value is a number or an initial byte value: never an object's state, never leftover unless initial. -/
theorem Solo.wv_num {w : E} (hw : X.Writes w) (hi : ¬X.IsInit w) : ∃ n, X.wv w = .num n := by
  obtain ⟨i, fp, n, -, h⟩ := Solo.writes hx hs hw hi
  exact ⟨n, by simp [Exec.wv, h, Exec.acc?]⟩

/-- Every byte a read reads is written as a number or a byte's initial value, never an object's state. -/
theorem Solo.src_obj {w r : E} {l : Loc} (hrf : X.rf w l r) : (X.wv w).obj = false := by
  by_cases hi : X.IsInit w
  · obtain ⟨l', v, h⟩ := hi
    obtain ⟨-, hr, hwl, -⟩ := hadm.wf.rf_wf w l r hrf
    have hl : l = l' := by simpa [Exec.In, Exec.fp, Ev.fp, h] using hwl
    subst hl
    by_cases hri : X.IsInit r
    · obtain ⟨_, _, h'⟩ := hri; simp [Exec.Reads, Exec.acc?, h'] at hr
    obtain ⟨i, fp, a, -, hr', hfp, -⟩ := Solo.acc hx hs (.inl hr) hri
    obtain ⟨-, -, -, hrl⟩ := hadm.wf.rf_wf w l r hrf
    have hb := hfp l (by simpa [Exec.In, Exec.fp, Ev.fp, hr'] using hrl)
    simp only [Exec.wv, h, Solo.init hx hs h, KLaunch.init_byte_obj ℓ d hb, Exec.acc?, Op.mapR]
  · obtain ⟨n, h⟩ := Solo.wv_num hx hs hadm (hadm.wf.rf_wf w l r hrf).1 hi
    rw [h]; rfl

/-- A read returns a number. -/
theorem Solo.rv_num {r : E} (hr : X.Reads r) : ∃ n, X.rv r = .num n := by
  obtain ⟨n, hn⟩ := (hadm.wf.rv_wf r hr).number fun w l hrf => Solo.src_obj hx hs hadm hrf
  exact ⟨n, hn⟩

omit hadm in
/-- **No race**: only `t0` accesses memory, at most one event per record position. -/
theorem Solo.not_race : ¬X.Race := by
  have hx' := hx
  obtain ⟨name, -, -, hn, hro, -⟩ := hx'
  have hshape : ∀ e, (∃ l v, X.ev e = .init l v) ∨ (∃ t r k, X.ev e = .own t r k .exit) ∨
      ∃ i fp a, X.ev e = .own t0 (t0, i) 0 (.acc ⟨fp, a⟩) ∧ ((∃ v, a = .read .weak .ret v) ∨ ∃ n, a = .write .weak n) :=
    fun e => by
      rcases hs.cases hn e with ⟨l, h⟩ | h | ⟨i, fp, a, -, -, h, -, ha⟩
      · exact .inl ⟨_, _, h⟩
      · exact .inr (.inl h)
      · exact .inr (.inr ⟨i, fp, a, h, ha⟩)
  exact race_free_one (t0 := t0) hro
    (fun e hm hi => by obtain ⟨i, fp, a, -, h, -⟩ := Solo.acc hx hs hm hi; exact ⟨i, 0, fp, a, h⟩)
    (fun a b i k fp fp' y y' ha hb _ => by
      have hk : ∀ e fp y, X.ev e = .own t0 (t0, i) k (.acc ⟨fp, y⟩) → k = 0 := fun e fp y he => by
        rcases hshape e with ⟨_, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, _, h, -⟩ <;> rw [he] at h <;> cases h; rfl
      obtain rfl := hk a fp y ha
      exact Solo.eq_of_pos hx hs ha hb)

/-- **No fault and no hang**, where every byte a load reads starts as a number (not leftover contents). -/
theorem Solo.safe (hinit : ∀ i fp v, (i, 0, 0, .acc ⟨fp, .read .weak .ret v⟩) ∈ positions (runs t0) →
      ∀ l ∈ fp, ℓ.init d l ≠ .leftover) : ¬X.Faulty ∧ ∀ D, ¬X.HangAt D := by
  have hx' := hx
  obtain ⟨name, hinj, -, hn, hro, -, -, hspace, -⟩ := hx'
  -- an event that is no access of `t0`: an initial value or an exit
  have hshape : ∀ e, (∃ l v, X.ev e = .init l v) ∨ (∃ t r k, X.ev e = .own t r k .exit) ∨
      ∃ i fp a, X.ev e = .own t0 (t0, i) 0 (.acc ⟨fp, a⟩) ∧ ((∃ v, a = .read .weak .ret v) ∨ ∃ n, a = .write .weak n) :=
    fun e => by
      rcases hs.cases hn e with ⟨l, h⟩ | h | ⟨i, fp, a, -, -, h, -, ha⟩
      · exact .inl ⟨_, _, h⟩
      · exact .inr (.inl h)
      · exact .inr (.inr ⟨i, fp, a, h, ha⟩)
  have hrace : ¬X.Race := Solo.not_race hx hs
  refine ⟨?_, fun _ => not_hang fun e => ?_⟩
  · rintro ((hr | ⟨i, -, w', l, hrf, hwv⟩ | ⟨a', hmb, -⟩ | hinv | ⟨i, w', ⟨t, r, k, fp, v', h⟩, -⟩ |
      ⟨i₁, w', -, -, -, hu, -⟩) | ⟨y, l, remote | ⟨-, i₂, r₂, hu₂, -⟩, -⟩ | ⟨w, hwv, -⟩)
    · exact hrace hr
    · -- a read of leftover contents: of an initial value, which `hinit` excludes
      by_cases hwi : X.IsInit w'
      · obtain ⟨l', v, hw⟩ := hwi
        obtain ⟨-, hr, hwl, hrl⟩ := hadm.wf.rf_wf w' l i hrf
        have hl : l = l' := by simpa [Exec.In, Exec.fp, hw] using hwl
        subst hl
        obtain ⟨i', fp, a, hm, h, -, ⟨v'', rfl⟩ | ⟨n, rfl⟩⟩ := Solo.acc hx hs (.inl hr) hr.not_init
        · refine hinit i' fp v'' hm l (by simpa [Exec.In, Exec.fp, Ev.fp, h] using hrl) ?_
          rw [← Solo.init hx hs hw]; simpa [Exec.wv, hw, Exec.acc?] using hwv
        · simp [Exec.Reads, Exec.acc?, h, Op.reads] at hr
      · obtain ⟨n, h⟩ := Solo.wv_num hx hs hadm (hadm.wf.rf_wf w' l i hrf).1 hwi
        rw [h] at hwv; cases hwv
    · -- no mbarrier update
      rcases hshape a' with ⟨l', x, h⟩ | ⟨t, r, k, h⟩ | ⟨i, fp, a, h, ⟨v, rfl⟩ | ⟨n, rfl⟩⟩ <;>
        simp [Exec.mbUpdate, Exec.upd?, h, Exec.acc?] at hmb
    · rcases hinv with ⟨e', a', ha, hdef⟩ | ⟨w1, w2, hco, -, hob, hpw⟩ | ⟨w, l, hst, -⟩
      · -- every access is defined: a load of a number, a store
        rcases hshape e' with ⟨l', x, h⟩ | ⟨t, r, k, h⟩ | ⟨i, fp, a, h, ⟨v, rfl⟩ | ⟨n, rfl⟩⟩
        · simp [Exec.acc?, h] at ha
        · simp [Exec.acc?, h] at ha
        · simp [Exec.acc?, h] at ha; subst ha
          have hr : X.Reads e' := by simp [Exec.Reads, Exec.acc?, h, Op.reads]
          have hi : ¬X.IsInit e' := fun ⟨_, _, h'⟩ => by rw [h] at h'; cases h'
          obtain ⟨n, hv⟩ := Solo.rv_num hx hs hadm hr
          simp [Exec.rv, h, Op.rv?, Exec.acc?] at hv; subst hv
          simp [Op.defined, Val.obj] at hdef
        · simp [Exec.acc?, h] at ha; subst ha; simp [Op.defined] at hdef
      · -- no object is overwritten: a byte's initial value is no object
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
              rcases Prog.name_cases hn hs.units f with ⟨l', hnm, h'⟩ | ⟨_, _, _, _, _, -, -, h'⟩
              · rw [hf] at h'; obtain ⟨rfl, -⟩ := Event.init.inj h'; exact hnm
              · rw [hf] at h'; cases h'
            have : w1 = w2 := hinj ((key w1 x h).trans (key w2 x2 h2).symm)
            subst this; exact hadm.wf.co_irrefl _ hco
          · obtain ⟨i, fp, n, -, h2⟩ := Solo.writes hx hs hw2 hi2
            obtain ⟨i', fp', a, -, h2', hfp, -⟩ := Solo.acc hx hs (.inr hw2) hi2
            rw [h2] at h2'; cases h2'
            have hb := hfp l (by simpa [Exec.In, Exec.fp, Ev.fp, h2] using hl2)
            simp only [Exec.wv, h, Solo.init hx hs h, KLaunch.init_byte_obj ℓ d hb, Exec.acc?, Op.mapR] at hob; cases hob
        · obtain ⟨n, h⟩ := Solo.wv_num hx hs hadm hw1 hi1
          rw [h] at hob; cases hob
      · -- no solo event is strong
        rcases hshape w with ⟨_, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, _, h, ⟨_, rfl⟩ | ⟨_, rfl⟩⟩ <;>
          simp [Exec.strong, Exec.scope?, h, Op.scope?, Exec.acc?] at hst
    · rcases hshape i with ⟨_, _, h'⟩ | ⟨_, _, _, h'⟩ | ⟨_, _, _, h', ⟨_, rfl⟩ | ⟨_, rfl⟩⟩ <;> rw [h'] at h <;> cases h
    · rcases hshape w' with ⟨_, _, h'⟩ | ⟨_, _, _, h'⟩ | ⟨_, _, _, h', _⟩ <;> simp [Exec.issueOf, h'] at hu
    · -- every access is of non-shared bytes
      obtain ⟨i, fp, a, -, h, hfp, -⟩ := Solo.acc hx hs remote.1 remote.not_init
      have hsh := remote.2.2.1
      have hb := hfp l (by simpa [Exec.In, Exec.fp, Ev.fp, h] using remote.2.1)
      rw [hspace] at hsh
      rcases d.V.spaceOf_gridByte hb with h | h <;> simp [KLaunch.prog, h] at hsh
    · rcases hshape y with ⟨_, _, h'⟩ | ⟨_, _, _, h'⟩ | ⟨_, _, _, h', _⟩ <;> simp [Exec.issueOf, h'] at hu₂
    · -- no Tensor Memory held: the only allocator state is the initial one, every unit free
      by_cases hi : X.IsInit w
      · obtain ⟨l, x, h⟩ := hi
        simp only [Exec.wv, h, Solo.init hx hs h, Exec.acc?, Op.mapR] at hwv
        exact Bool.false_ne_true ((KLaunch.init_owed ℓ d _).symm.trans hwv)
      · obtain ⟨n, h⟩ := Solo.wv_num hx hs hadm (Exec.writes_of_owed hwv) hi
        rw [h] at hwv; cases hwv
  · rcases hshape e with ⟨l', x', h⟩ | ⟨t, r, k, h⟩ | ⟨i, fp, a, h, ⟨v, rfl⟩ | ⟨n, rfl⟩⟩ <;>
      simp [Exec.blocks, h, Op.blocks, Exec.acc?]

omit hx hs hadm in
/-- **No hang of runs stopped anywhere** (`Prog.Hangs`) where in every run of the threads `t0` alone accesses memory:
nothing blocks (`not_hang`). -/
theorem Solo.not_hangs
    (hs : ∀ runs, (∀ th, ∃ s, Run ((ℓ.prog d).env th) ((ℓ.prog d).env th).start (runs th) s) → Solo runs t0) :
    ¬(ℓ.prog d).Hangs := by
  rintro ⟨runs, hsched, E, X, D, _, ⟨name, -, -, hn, -⟩, hh, hth⟩
  have hR := (Prog.Runs.of_post hsched hth).1
  have hs' := hs runs hR
  refine not_hang (fun e => ?_) hh.whole
  rcases hs'.cases hn e with ⟨l, h⟩ | ⟨t, r, k, h⟩ | ⟨i, fp, a, -, -, h, -, ⟨v, rfl⟩ | ⟨n, rfl⟩⟩ <;>
    simp [Exec.blocks, h, Op.blocks, Exec.acc?]

/-- A load no earlier store of `t0` overlaps reads every byte from its initial value. -/
theorem Solo.read_src {r : E} {i : Nat} {fp : List Loc} {u : Val}
    (hr : X.ev r = .own t0 (t0, i) 0 (.acc ⟨fp, .read .weak .ret u⟩))
    (hno : ∀ i' fp' n, (i', 0, 0, .acc ⟨fp', .write .weak n⟩) ∈ positions (runs t0) → i' < i → ∀ l ∈ fp', l ∉ fp) :
    ∀ w l, X.rf w l r → X.IsInit w := by
  intro w l hrf
  by_contra hwi
  obtain ⟨hw, -, hwl, hrl⟩ := hadm.wf.rf_wf w l r hrf
  obtain ⟨i', fp', n, hm, h⟩ := Solo.writes hx hs hw hwi
  have hri : ¬X.IsInit r := fun ⟨_, _, h'⟩ => by rw [hr] at h'; cases h'
  have hl' : l ∈ fp' := by simpa [Exec.In, Exec.fp, Ev.fp, h] using hwl
  have hl : l ∈ fp := by simpa [Exec.In, Exec.fp, Ev.fp, hr] using hrl
  rcases lt_trichotomy i' i with hlt | rfl | hlt
  · exact hno i' fp' n hm hlt l hl' hl
  · obtain rfl := Solo.eq_of_pos hx hs h hr; rw [h] at hr; cases hr
  · obtain ⟨_, -, -, -, hro, -⟩ := hx
    exact hadm.not_cause_rf hrf (Exec.not_nc_acc hr) (cause_of_po hro hr h (.inl hlt))

/-- **A load no earlier store of `t0` overlaps returns its bytes' initial number**: where byte `j` of its `k` bytes
starts as `y`'s byte `j`, it returns a number equal to `y` below `256^k`. -/
theorem Solo.read {i : Nat} {fp : List Loc} {u : Val}
    (hp : (i, 0, 0, .acc ⟨fp, .read .weak .ret u⟩) ∈ positions (runs t0))
    (hno : ∀ i' fp' n, (i', 0, 0, .acc ⟨fp', .write .weak n⟩) ∈ positions (runs t0) → i' < i → ∀ l ∈ fp', l ∉ fp)
    (y : Nat) (hy : ∀ j l, fp[j]? = some l → ℓ.init d l = .num (y / 256 ^ j % 256)) :
    ∃ x, u = .num x ∧ x % 256 ^ fp.length = y % 256 ^ fp.length := by
  obtain ⟨r, hr⟩ := Solo.event hx hs hp
  have hrd : X.Reads r := by simp [Exec.Reads, Exec.acc?, hr, Op.reads]
  have hri : ¬X.IsInit r := fun ⟨_, _, h⟩ => by rw [hr] at h; cases h
  obtain ⟨x, hx1, hx2⟩ := rv_of_inits hadm hrd (fp := fp) (by simp [Exec.fp, hr, Ev.fp]) y
    (Solo.read_src hx hs hadm hr hno)
    (fun j l v w hl hw => by rw [Solo.init hx hs hw, hy j l hl])
    (fun l hl => by
      obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hl
      rw [hx.space]; exact init_num_bits ℓ d (hy j l hj))
  exact ⟨x, by rw [← hx1]; simp [Exec.rv, hr, Op.rv?, Exec.acc?], hx2⟩

/-- **A store no other store of `t0` overlaps** is the coherence-last write of its bytes, and the only non-initial
write overlapping it. -/
theorem Solo.write {i : Nat} {fp : List Loc} {n : Nat} (hw : (i, 0, 0, .acc ⟨fp, .write .weak n⟩) ∈ positions (runs t0))
    (hsole : ∀ i' fp' n', (i', 0, 0, .acc ⟨fp', .write .weak n'⟩) ∈ positions (runs t0) → i' ≠ i → ∀ l ∈ fp', l ∉ fp) :
    ∃ st, X.ev st = .own t0 (t0, i) 0 (.acc ⟨fp, .write .weak n⟩) ∧ X.Writes st ∧ ¬X.IsInit st ∧ X.fp st = fp ∧
      X.wv st = .num n ∧ (∀ w, X.Writes w → X.Overlap w st → w ≠ st → X.co w st) ∧
      ∀ w, X.Writes w → ¬X.IsInit w → X.Overlap w st → w = st := by
  obtain ⟨st, hest⟩ := Solo.event hx hs hw
  have hstw : X.Writes st := by simp [Exec.Writes, Exec.acc?, hest, Op.writes]
  have hsti : ¬X.IsInit st := fun ⟨_, _, h⟩ => by rw [hest] at h; cases h
  have honly : ∀ w, X.Writes w → ¬X.IsInit w → X.Overlap w st → w = st := fun w hw' hi ⟨l, hl1, hl2⟩ => by
    obtain ⟨i', fp', n', hm, h⟩ := Solo.writes hx hs hw' hi
    by_cases hii : i' = i
    · subst hii; exact Solo.eq_of_pos hx hs h hest
    · exact (hsole i' fp' n' hm hii l (by simpa [Exec.In, Exec.fp, Ev.fp, h] using hl1)
        (by simpa [Exec.In, Exec.fp, Ev.fp, hest] using hl2)).elim
  refine ⟨st, hest, hstw, hsti, by simp [Exec.fp, hest, Ev.fp], by simp [Exec.wv, hest, Exec.acc?], ?_, honly⟩
  exact LemLast.co_last hadm hstw hsti fun w' hw' hov hi' hne => absurd (honly w' hw' hi' hov) hne

/-- **`t0`'s one store** is the coherence-last write of its bytes and the only non-initial write. -/
theorem Solo.write_only {i : Nat} {fp : List Loc} {n : Nat}
    (hw : (i, 0, 0, .acc ⟨fp, .write .weak n⟩) ∈ positions (runs t0))
    (hone : ∀ i' fp' n', (i', 0, 0, .acc ⟨fp', .write .weak n'⟩) ∈ positions (runs t0) → i' = i) :
    ∃ st, X.ev st = .own t0 (t0, i) 0 (.acc ⟨fp, .write .weak n⟩) ∧ X.Writes st ∧ ¬X.IsInit st ∧ X.fp st = fp ∧
      X.wv st = .num n ∧ (∀ w, X.Writes w → X.Overlap w st → w ≠ st → X.co w st) ∧
      ∀ w, X.Writes w → ¬X.IsInit w → w = st := by
  obtain ⟨st, hest, h1, h2, h3, h4, h5, -⟩ :=
    Solo.write hx hs hadm hw fun i' fp' n' hm hne => absurd (hone i' fp' n' hm) hne
  refine ⟨st, hest, h1, h2, h3, h4, h5, fun w hw' hi => ?_⟩
  obtain ⟨i', fp', n', hm, h⟩ := Solo.writes hx hs hw' hi
  obtain rfl := hone i' fp' n' hm
  exact Solo.eq_of_pos hx hs h hest

end Exec

end Lachesis
