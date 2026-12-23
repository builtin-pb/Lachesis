import Proofs.Small.LastArriver.Defined

/-!
# The last arriver: its events, no fault, no hang, its output

The kernel is `Kernel.lean`'s `text`. Every theorem here is for its one-dimensional launches (`KLaunch.line`, `launch`):
`G < 2^31` CTAs of `B ≤ 1024` threads.

* **The events** (`ev_shape`, from `ann` at every line, `ann_shape`), for any pointers below `2^64`: an event of an admitted
  execution of runs stopped anywhere is an initial value, or thread `t`'s one event of its record `i` (`glob_shape`, `EvShape.acc_unique`).
  That event (`Shape`) is an exit, a parameter's load (records 3–6), or one of the following, for thread 0 of CTA `c`
  only (`Rec0`): the input's load of word `c` (record 10), the partial's store of word `c` (12),
  `fence.acq_rel.gpu` (13), the counter's atom (14), `fence.acquire.gpu` (15). For the last arriver only (`Last`: its
  atom returned `G − 1`) it is also a partial's load of a word `j < G` (after 15) or the store of `out` (record
  `24 + 8G`).
* **No hang** (`not_hangs`), for any pointers: the program does not hang (`Prog.Hangs`, over runs stopped anywhere). No
  record of the kernel waits (`ann_calm`), so no event blocks.

The other results are for launches the contract admits (`KLaunch.Admits`), under premises on the pointers and the
initial bytes:
* `Words allocs p n`: the pointer `p` names `n` aligned words of an allocation;
* `Apart`: the four ranges lie apart, `4G` bytes from the input's and from the partials' pointer, 4 bytes from the
  counter's and from the output's;
* `Zero`: the counter's bytes start at zero; `Filled`: the input's bytes start written, none leftover.

* **The counter** (`counted`), where the partials' pointer names `G` words (`Words`) and the ranges lie apart
  (`Apart`): in an admitted execution, the counter's bytes are a counted footprint (`CountedFp`), with the atoms as the
  counted read-modify-writes. Where the counter also starts at zero (`Zero`), each atom reads the number of atoms
  coherence-before it (`atom_count`), the atom reading `G − 1` has every other atom before it (`last_all`), and each
  CTA's partial store is caused before the last arriver's accesses after its acquire fence (`partial_cause`, through
  `CountedFp.publish`).
* **No fault** (`no_fault`), where the input's and the partials' pointers name `G` words and the counter's one
  (`Words`), the ranges lie apart (`Apart`), the counter starts at zero (`Zero`) and the input written (`Filled`): no
  admitted execution of runs stopped anywhere is faulty (`Exec.Faulty`).
* **The output** (`output`), for the same launches, `Filled` aside: in every admitted execution of complete runs, the
  last arriver's (`Last`) store of `out`'s word is the one write of its bytes beside their initial values, and it is
  coherence-last. It stores a left fold of the model's `add.rn.f32` from `+0` over the `G` partials in index order
  (`Folds`: each step a value `AluOp.gives`, which leaves a NaN's payload open), where partial `j` is the value CTA
  `j`'s thread 0 stored at record 12 (`load_reads`): the number its load of input word `j` (record 10) read
  (`partial_load`), which is the number the input word starts with (`input_read`: nothing writes the input). So the sum
  is the inputs', each taken from the launch.

* **Safe** (`safe`, `Prog.Safe`), where the output's pointer also names a word (`Words`): `defined`, the bound
  (`LastArriver.ends`), `no_fault` and `not_hangs`; `Theorem.lean`'s `claim` adds realizability
  (`Realizable.of_safe`), and `sums` states `output`.

Neither `no_fault` nor `output` asks anything of the output's pointer. `defined` (`Defined.lean`: the program
is not undefined), and so the claim's realizability, takes
`Words allocs pout 1`; on a launch without it, `output` may hold of no execution. `Apart` asks more than the claims may
need: a launch in place (`pin = ppart`) is not covered.
-/

namespace Lachesis.LastArriver

open Lachesis Lachesis.Front Lachesis.Exec
open Lachesis.K1 (e stw ex)
open Lachesis.K4 (ge off addr add ge_zero loop_lt ofInt_addr addr_mod)

set_option linter.unusedSectionVars false

/-! ## A thread's records -/

/-- **The last arriver's run**: its records 13–15 are the fences and the atom between them, which read
`%nctaid.x - 1` (the comparison `last` fails). -/
def Last (rs : List (StepOut Loc)) (g : Nat) : Prop :=
  ∃ la u k, rs[13]? = some fa ∧ rs[14]? = some (atm la u) ∧ rs[15]? = some fq ∧ Loaded 4 u k ∧ last k g = 0

/-- **Thread 0's records past its parameters' loads**, at the pointers `n0 … n3`: the input's load (record 10), the
partial's store (12), the fences (13, 15) around the atom (14), the release fence before it; past them, in the last arriver's run (`Last`), a load
of a partial `j` below `g`'s low 32 bits and the store to `out`. -/
def Rec0 (env : Env Reg Loc) (c g : Nat) (rs : List (StepOut Loc)) (n0 n1 n2 n3 i : Nat) (r : StepOut Loc) : Prop :=
  (i = 10 ∧ ∃ ls x, r = ldx ls x ∧ env.bytes (.sp .global) 4 4 (addr n0 c) = some ls) ∨
  (i = 12 ∧ ∃ ls m, r = stw ls m ∧ env.bytes (.sp .global) 4 4 (addr n1 c) = some ls) ∨
  (i = 13 ∧ r = fa) ∨
  (i = 14 ∧ rs[13]? = some fa ∧ (∃ ls m, rs[12]? = some (stw ls m) ∧ env.bytes (.sp .global) 4 4 (addr n1 c) = some ls) ∧
    ∃ la u, r = atm la u ∧ env.bytes (.sp .global) 4 4 (n2 % 2 ^ 64) = some la) ∨
  (i = 15 ∧ r = fq) ∨
  (15 < i ∧ Last rs g ∧
    ((∃ j ls y, r = ldx ls y ∧ env.bytes (.sp .global) 4 4 (addr n1 j) = some ls ∧ j < g % 2 ^ 32) ∨
      i = 24 + 8 * (g % 2 ^ 32) ∧ ∃ lo f, r = stw lo f ∧ env.bytes (.sp .global) 4 4 (n3 % 2 ^ 64) = some lo))

/-- **A record of a thread `t` of CTA `c` holding an event**: its exit, a parameter's load (records 3–6), or, for
thread 0, one `Rec0` names. -/
def Shape (env : Env Reg Loc) (c t g : Nat) (rs : List (StepOut Loc)) (n0 n1 n2 n3 i : Nat) (r : StepOut Loc) : Prop :=
  r = ex ∨ (i = 3 ∧ ∃ w, r = ldx p0 w) ∨ (i = 4 ∧ ∃ w, r = ldx p1 w) ∨ (i = 5 ∧ ∃ w, r = ldx p2 w) ∨
    (i = 6 ∧ ∃ w, r = ldx p3 w) ∨ (t = 0 ∧ Rec0 env c g rs n0 n1 n2 n3 i r)

/-- A loop's events: iteration `j`'s load, its record 4. -/
theorem mem_posFrom_loopR (xs : List It) (n : Nat) (y : Nat × Nat × Nat × Ev Loc) :
    y ∈ posFrom n (loopR xs) ↔ ∃ j it, xs[j]? = some it ∧ y = (n + 8 * j + 4, 0, 0, .acc ⟨it.inp, .read .weak .ret it.x⟩) := by
  have hrecs : ∀ m (it : It), posFrom m it.recs = [(m + 4, 0, 0, .acc ⟨it.inp, .read .weak .ret it.x⟩)] :=
    fun m it => by simp [posFrom, It.recs, e, ldx, List.zipIdx_cons]
  simp only [loopR, mem_posFrom_flatMap (f := It.recs) (k := 8) (fun _ => rfl), hrecs, List.mem_singleton]

theorem posFrom_pre (w0 w1 w2 w3 : Val) : posFrom 0 (pre w0 w1 w2 w3) =
    [(3, 0, 0, .acc ⟨p0, .read .weak .ret w0⟩), (4, 0, 0, .acc ⟨p1, .read .weak .ret w1⟩),
      (5, 0, 0, .acc ⟨p2, .read .weak .ret w2⟩), (6, 0, 0, .acc ⟨p3, .read .weak .ret w3⟩)] := rfl

theorem posFrom_mid (w0 w1 w2 w3 : Val) (ls : List Loc) (x : Val) (ls' : List Loc) (m : Nat) (la : List Loc) (u : Val) :
    posFrom 0 (mid w0 w1 w2 w3 ls x ls' m la u) =
    [(3, 0, 0, .acc ⟨p0, .read .weak .ret w0⟩), (4, 0, 0, .acc ⟨p1, .read .weak .ret w1⟩),
      (5, 0, 0, .acc ⟨p2, .read .weak .ret w2⟩), (6, 0, 0, .acc ⟨p3, .read .weak .ret w3⟩),
      (10, 0, 0, .acc ⟨ls, .read .weak .ret x⟩), (12, 0, 0, .acc ⟨ls', .write .weak (m % 2 ^ (8 * 4))⟩),
      (13, 0, 0, .fence (.thread .acqRel .gpu)),
      (14, 0, 0, .acc ⟨la, .rmw (.strong (.relaxed, .relaxed) .gpu) (.atom (.alu (.add 32)) [1] 4) (some .ret) u⟩),
      (15, 0, 0, .fence (.thread .acquire .gpu))] := rfl

theorem mid_length (w0 w1 w2 w3 : Val) (ls : List Loc) (x : Val) (ls' : List Loc) (m : Nat) (la : List Loc) (u : Val) :
    (mid w0 w1 w2 w3 ls x ls' m la u).length = 16 := rfl

theorem pre_length (w0 w1 w2 w3 : Val) : (pre w0 w1 w2 w3).length = 7 := rfl

/-- The last arriver's `out` store, in its complete run. -/
theorem out_pos {w0 w1 w2 w3 : Val} {ls : List Loc} {x : Val} {ls' : List Loc} {m : Nat} {la : List Loc} {u : Val}
    {xs : List It} {lo : List Loc} {f : Nat} :
    (24 + 8 * xs.length, 0, 0, .acc ⟨lo, .write .weak (f % 2 ^ (8 * 4))⟩) ∈
      positions (mid w0 w1 w2 w3 ls x ls' m la u ++ [e, e, e, e, e, e] ++ loopR xs ++ [e, e, stw lo f, ex]) := by
  simp only [positions, posFrom_append, List.mem_append, List.length_append, mid_length, loopR_length,
    List.length_cons, List.length_nil]
  right
  simp [posFrom, List.zipIdx_cons, e, stw, ex]
  omega

/-- The last arriver's load of iteration `j`, in its complete run. -/
theorem load_pos {w0 w1 w2 w3 : Val} {ls : List Loc} {x : Val} {ls' : List Loc} {m : Nat} {la : List Loc} {u : Val}
    {xs : List It} {lo : List Loc} {f : Nat} {j : Nat} {it : It} (hj : xs[j]? = some it) :
    (26 + 8 * j, 0, 0, .acc ⟨it.inp, .read .weak .ret it.x⟩) ∈
      positions (mid w0 w1 w2 w3 ls x ls' m la u ++ [e, e, e, e, e, e] ++ loopR xs ++ [e, e, stw lo f, ex]) := by
  simp only [positions, posFrom_append, List.mem_append, List.length_append, mid_length, List.length_cons,
    List.length_nil, mem_posFrom_loopR]
  exact .inl (.inr ⟨j, it, hj, by simp; omega⟩)

theorem Its.left {env : Env Reg Loc} {n1 : Nat} {xs ys : List It} (h : Its env n1 (xs ++ ys)) : Its env n1 xs :=
  fun j it hj => h j it (by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 hj).1]; exact hj)

theorem Its.last {env : Env Reg Loc} {n1 : Nat} {xs : List It} {it : It} (h : Its env n1 (xs ++ [it])) :
    env.bytes (.sp .global) 4 4 (addr n1 xs.length) = some it.inp := h _ _ (by simp)

/-- A failed loop test after at most `g` iterations: exactly `g` (as a 32-bit count). -/
theorem ge_len {m g : Nat} (hm : m ≤ g % 2 ^ 32) (h : ge m g ≠ 0) : m = g % 2 ^ 32 := by
  have := mt (ge_zero (m := m) (n0 := g) (by omega)).2 h
  omega

/-- A loop's index below `%nctaid.x`'s low 32 bits, from the hypotheses `ann` gives. -/
macro "bound_tac" : tactic => `(tactic| first
  | omega
  | exact (ge_zero (by omega)).1 ‹_›
  | (have := (List.getElem?_eq_some_iff.1 ‹_›).1; omega)
  | (have := (List.getElem?_eq_some_iff.1 ‹_›).1; simp at this; omega))

/-- `Rec0`'s arms, closed from the hypotheses `ann` gives. -/
macro "rec0_close" : tactic => `(tactic| first
  | exact .inl ⟨rfl, _, _, rfl, ‹_›⟩
  | exact .inr (.inl ⟨rfl, _, _, rfl, ‹_›⟩)
  | exact .inr (.inr (.inl ⟨rfl, rfl⟩))
  | exact .inr (.inr (.inr (.inl ⟨rfl, rfl, ⟨_, _, rfl, ‹_›⟩, _, _, rfl, ‹_›⟩)))
  | exact .inr (.inr (.inr (.inr (.inl ⟨rfl, rfl⟩))))
  | (refine .inr (.inr (.inr (.inr (.inr ⟨by omega, ⟨_, _, _, rfl, rfl, rfl, ‹_›, ‹_›⟩, ?_⟩))))
     first
      | exact .inr ⟨by have := ge_len ‹_ ≤ _ % 2 ^ 32› ‹ge _ _ ≠ 0›; omega, _, _, rfl, ‹_›⟩
      | exact .inl ⟨_, _, _, rfl, ‹Its _ _ _› _ _ ‹_›, by bound_tac⟩
      | exact .inl ⟨_, _, _, rfl, Its.left ‹Its _ _ _› _ _ ‹_›, by bound_tac⟩
      | exact .inl ⟨_, _, _, rfl, Its.last ‹Its _ _ _›, by bound_tac⟩
      | exact .inl ⟨_, _, _, rfl, ‹_›, by bound_tac⟩))

/-- `Shape`'s arms. -/
macro "shape_close" : tactic => `(tactic| first
  | exact .inl rfl
  | exact .inr (.inl ⟨rfl, _, rfl⟩)
  | exact .inr (.inr (.inl ⟨rfl, _, rfl⟩))
  | exact .inr (.inr (.inr (.inl ⟨rfl, _, rfl⟩)))
  | exact .inr (.inr (.inr (.inr (.inl ⟨rfl, _, rfl⟩))))
  | (refine .inr (.inr (.inr (.inr (.inr ⟨rfl, ?_⟩)))); rec0_close))

set_option maxHeartbeats 4000000 in
/-- **Every record of an annotated run holding an event** is one `Shape` names, at the parameters' values `N0 … N3`
that every loaded parameter's register holds (`hpar`). -/
theorem ann_shape {env : Env Reg Loc} {c t g : Nat} {s : TState Reg} {rs : List (StepOut Loc)}
    (hA : KAnn 33 (ann env c t g) s rs) {N0 N1 N2 N3 : Nat}
    (hpar : ∀ {w0 w1 w2 w3 n0 n1 n2 n3}, pre w0 w1 w2 w3 <+: rs → Par w0 w1 w2 w3 n0 n1 n2 n3 →
      n0 = N0 ∧ n1 = N1 ∧ n2 = N2 ∧ n3 = N3)
    {i : Nat} {x : Ev Loc} (hp : (i, 0, 0, x) ∈ positions rs) : Shape env c t g rs N0 N1 N2 N3 i ⟨[[x]], []⟩ := by
  obtain ⟨-, hle, hA⟩ := hA
  obtain ⟨k, hpc⟩ : ∃ k, s.pc = k := ⟨_, rfl⟩
  rw [hpc] at hA hle
  interval_cases k
  all_goals simp only [ann, Arr] at hA
  all_goals (try casesm* _ ∧ _, ∃ _, _, _ ∨ _)
  all_goals subst_vars
  all_goals try
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hpar (List.prefix_append _ _) (by assumption)
  all_goals simp only [positions, posFrom_append, List.mem_append, posFrom_mid, posFrom_pre, mid_length, pre_length,
    loopR_length, List.length_cons, List.length_nil, mem_posFrom_loopR, List.append_assoc] at hp
  all_goals simp [posFrom, List.zipIdx_cons, e, ldx, stw, ex, fa, atm] at hp
  all_goals (try casesm* _ ∨ _, _ ∧ _, ∃ _, _)
  all_goals subst_vars
  all_goals shape_close

/-! ## Global bytes -/

/-- In a launch of a kernel the kit pins, a global address names what `allocLoc` gives, for every thread. -/
theorem locate_global {d : KDecoded} {cd sr ps} (hD : d.Is cd sr ps) (ℓ : KLaunch) (c t al n : Nat) :
    (ℓ.env d c t).locate (.sp .global) al n = ℓ.allocLoc al n := by
  simp only [KLaunch.env, Front.threadEnv, KLaunch.locate, hD.locateIn_global]

/-- **A global access's bytes are every thread's.** -/
theorem bytes_global {d : KDecoded} {cd sr ps} (hD : d.Is cd sr ps) (ℓ : KLaunch) (c t c' t' al k n : Nat) :
    (ℓ.env d c t).bytes (.sp .global) al k n = (ℓ.env d c' t').bytes (.sp .global) al k n := by
  simp only [Env.bytes, locate_global hD]

/-- **A global access's byte is what one of its addresses names.** -/
theorem bytes_loc {d : KDecoded} {cd sr ps} (hD : d.Is cd sr ps) (ℓ : KLaunch) {c t al k n : Nat} {ls : List Loc}
    (h : (ℓ.env d c t).bytes (.sp .global) al k n = some ls) {l : Loc} (hl : l ∈ ls) :
    ∃ j < k, ℓ.allocLoc 1 (n + j) = some l := by
  unfold Env.bytes at h
  by_cases hg : ((ℓ.env d c t).locate (.sp .global) al n).isSome
  swap
  · simp [hg, guard] at h
  simp only [hg, guard, ite_true, pure_bind] at h
  obtain ⟨j, hj, hl'⟩ := mapM_mem h l hl
  rw [locate_global hD] at hl'
  exact ⟨j, List.mem_range.1 hj, hl'⟩

/-- **Two global accesses sharing a byte** have addresses `j < k` and `j' < k'` past theirs that are one. -/
theorem bytes_meet {d : KDecoded} {cd sr ps} (hD : d.Is cd sr ps) (ℓ : KLaunch) {c t c' t' al al' k k' n n' : Nat}
    {ls ls' : List Loc} (h : (ℓ.env d c t).bytes (.sp .global) al k n = some ls)
    (h' : (ℓ.env d c' t').bytes (.sp .global) al' k' n' = some ls') {l : Loc} (hl : l ∈ ls) (hl' : l ∈ ls') :
    ∃ j < k, ∃ j' < k', n + j = n' + j' := by
  obtain ⟨j, hj, h1⟩ := bytes_loc hD ℓ h hl
  obtain ⟨j', hj', h2⟩ := bytes_loc hD ℓ h' hl'
  exact ⟨j, hj, j', hj', allocLoc_inj h1 h2⟩

/-! ## The execution's events -/

section Exec

variable {d : KDecoded} (hd : decodeKernelText text = .ok d) {G B D pin ppart pctr pout : Nat} {allocs : List Alloc}
  (hG : G < 2 ^ 31) (hB : B ≤ 1024) {runs : Th G B D pin ppart pctr pout allocs → List (StepOut Loc)}
  (hrun : ∀ th, ∃ s, Run (((launch G B D pin ppart pctr pout allocs).prog d).env th)
    (((launch G B D pin ppart pctr pout allocs).prog d).env th).start (runs th) s)
  {E : Type} {X : Exec (ids (Th G B D pin ppart pctr pout allocs) Nat Nat Loc) E}
  (hx : ((launch G B D pin ppart pctr pout allocs).prog d).Executes runs X)
include hd hG hB hrun hx

variable (hadm : X.Admitted) (hpp : pin < 2 ^ 64 ∧ ppart < 2 ^ 64 ∧ pctr < 2 ^ 64 ∧ pout < 2 ^ 64)
include hadm hpp

/-- **What an event is**: an initial value, or the one event of a thread's record that `Shape` names, at the
arguments (`par_eq`). -/
theorem ev_shape (e : E) : X.IsInit e ∨ ∃ t i x, X.ev e = .own t (t, i) 0 x ∧ (runs t)[i]? = some ⟨[[x]], []⟩ ∧
    Shape ((launch G B D pin ppart pctr pout allocs).env d t.1 t.2) t.1 t.2 G (runs t) pin ppart pctr pout i
      ⟨[[x]], []⟩ := by
  rcases (glob_shape hd hG hB hrun).ev_cases hx.upTo (th_units hd hG hB hrun) e with ⟨l, h⟩ | ⟨t, i, k, j, x, h, rfl, rfl, hr, -⟩
  · exact .inl ⟨_, _, h⟩
  obtain ⟨s, g⟩ := hrun t
  exact .inr ⟨t, i, x, h, hr, ann_shape ((th_annot hd hG hB t).run g)
    (fun hpre hP => par_eq hd hG hB hx (Prog.runs_later hrun) hadm hpp hpre hP) (mem_positions hr)⟩

end Exec

/-! ## The counter -/

/-- A record that waits nowhere: its one event, if an access, does not block (`Op.blocks`). -/
def Calm (r : StepOut Loc) : Prop := ∀ x fp a, r = ⟨[[x]], []⟩ → x = .acc ⟨fp, a⟩ → a.blocks = false

set_option maxHeartbeats 2000000 in
/-- **No annotated record waits**: the kernel has no barrier, no mbarrier and no polling loop. -/
theorem ann_calm {env : Env Reg Loc} {c t g : Nat} {s : TState Reg} {rs : List (StepOut Loc)}
    (hA : KAnn 33 (ann env c t g) s rs) : ∀ r ∈ rs, Calm r := by
  obtain ⟨-, hle, hA⟩ := hA
  obtain ⟨k, hpc⟩ : ∃ k, s.pc = k := ⟨_, rfl⟩
  rw [hpc] at hA hle
  have hc : ∀ {r : StepOut Loc}, (∀ x, r = ⟨[[x]], []⟩ → ∀ fp a, x = .acc ⟨fp, a⟩ → a.blocks = false) → Calm r :=
    fun h x fp a hr hx => h x hr fp a hx
  have hl : ∀ xs, ∀ r ∈ loopR xs, Calm r := by
    intro xs r hr
    simp only [loopR, List.mem_flatMap, It.recs] at hr
    obtain ⟨it, -, hr⟩ := hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> refine hc fun x h fp a hx => ?_ <;>
      simp only [e, ldx, StepOut.mk.injEq, List.cons.injEq, and_true, reduceCtorEq] at h
    all_goals (subst h; cases hx; rfl)
  interval_cases k
  all_goals simp only [ann, Arr] at hA
  all_goals (try casesm* _ ∧ _, ∃ _, _, _ ∨ _)
  all_goals subst_vars
  all_goals try simp only [mid, pre, List.forall_mem_append, List.forall_mem_cons]
  all_goals and_intros
  all_goals first
    | exact hl _
    | (refine hc fun x h fp a hx => ?_
       simp only [e, ex, fa, fq, ldx, stw, atm, StepOut.mk.injEq, List.cons.injEq, and_true,
         reduceCtorEq] at h
       all_goals (subst h; cases hx; all_goals rfl))
    | (intro _ h; cases h)

/-- A read none of whose sources writes an object's state returns a number (`Returns`). -/
theorem rv_num {I : Ids} [I.One] {E : Type} {G : Exec I E} (h : G.Admitted) {r : E} (hr : G.Reads r)
    (hs : ∀ w l, G.rf w l r → (G.wv w).obj = false) : ∃ n, G.rv r = .num n :=
  (h.wf.rv_wf r hr).number hs

/-- **The pointers' words lie apart**: `G` words from the input's and from the partials' pointer, one from the
counter's and from the output's. -/
def Apart (G pin ppart pctr pout : Nat) : Prop :=
  [(pin, 4 * G), (ppart, 4 * G), (pctr, 4), (pout, 4)].Pairwise fun p q => p.1 + p.2 ≤ q.1 ∨ q.1 + q.2 ≤ p.1

theorem cta_lt {G B D pin ppart pctr pout : Nat} {allocs : List Alloc} (t : Th G B D pin ppart pctr pout allocs) :
    (t.1 : Nat) < G := by
  have := t.1.isLt; simpa [KLaunch.nctas, KLaunch.line] using this

/-- An element's address inside an allocation of a launch the contract admits is the plain sum. -/
theorem addr_words {d : KDecoded} {G B D pin ppart pctr pout : Nat} {allocs : List Alloc}
    (hℓ : (launch G B D pin ppart pctr pout allocs).Admits d) {p m j : Nat} (hw : Words allocs p m) (hj : j < m)
    (hm : m < 2 ^ 32) : addr p j = p + 4 * j := by
  obtain ⟨a, o, A, hA, hp, ho, -⟩ := hw
  have hb := hℓ.2.2.2.2.1 A (List.mem_of_getElem? hA)
  exact K4.addr_eq (by omega) (by omega)

/-- `mapM`'s list is as long as its argument. -/
theorem length_mapM {α β : Type} {f : α → Option β} :
    ∀ {xs : List α} {ys : List β}, xs.mapM f = some ys → ys.length = xs.length
  | [], ys, h => by simp at h; subst h; rfl
  | x :: xs, ys, h => by
    rw [List.mapM_cons] at h
    cases hfx : f x with
    | none => simp [hfx] at h
    | some y0 =>
      cases hfl : xs.mapM f with
      | none => simp [hfx, hfl] at h
      | some ys' =>
        simp only [hfx, hfl, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq] at h
        subst h
        simp [length_mapM hfl]

/-- An access of `k` bytes reaches `k` bytes. -/
theorem bytes_length {env : Env Reg Loc} {sp : Win} {al k n : Nat} {ls : List Loc} (h : env.bytes sp al k n = some ls) :
    ls.length = k := by
  unfold Env.bytes at h
  by_cases hg : (env.locate sp al n).isSome
  swap
  · simp [hg, guard] at h
  simp only [hg, guard, ite_true, pure_bind] at h
  simpa using length_mapM h

/-- The last arriver's test: the count it read is `%nctaid.x − 1`. -/
theorem last_eq {k g : Nat} (h : last k g = 0) (hg : 0 < g) (hg' : g < 2 ^ 32) : k % 2 ^ 32 = g - 1 := by
  simp only [last, AluOp.apply, Cmp.on, Cmp.test, ite_true] at h
  have hg1 : (g + 4294967295) % 2 ^ 32 = g - 1 := by omega
  rw [hg1] at h
  by_contra hne
  have : toInt 32 k ≠ toInt 32 (g - 1) := by
    unfold toInt
    norm_num
    split_ifs <;> omega
  simp [this] at h

/-- The count `%nctaid.x − 1` passes the last arriver's test. -/
theorem last_of {k g : Nat} (h : k % 2 ^ 32 = g - 1) (hg : 0 < g) (hg' : g < 2 ^ 32) : last k g = 0 := by
  simp only [last, AluOp.apply, Cmp.on, Cmp.test, ite_true]
  have hg1 : (g + 4294967295) % 2 ^ 32 = g - 1 := by omega
  rw [hg1]
  have : toInt 32 k = toInt 32 (g - 1) := by
    unfold toInt
    rw [h, Nat.mod_eq_of_lt (show g - 1 < 2 ^ 32 by omega)]
  simp [this]

/-- **The word at `p` starts as zero**: each of its bytes' initial value (`KLaunch.init`). -/
def Zero (ℓ : KLaunch) (d : KDecoded) (p : Nat) : Prop :=
  ∀ j < 4, ∀ l, ℓ.allocLoc 1 (p + j) = some l → ℓ.init d l = .num 0

/-- **The `n` words from `p` start written**: no byte's initial value is leftover contents (`KLaunch.init`). -/
def Filled (ℓ : KLaunch) (d : KDecoded) (p n : Nat) : Prop :=
  ∀ j < 4 * n, ∀ l, ℓ.allocLoc 1 (p + j) = some l → ℓ.init d l ≠ .leftover

/-- A byte of the word at address `n`: its `q`-th, `q < 4`. -/
def Byte (ℓ : KLaunch) (n : Nat) (l : Loc) : Prop := ∃ q < 4, ℓ.allocLoc 1 (n + q) = some l

theorem byte_meet {ℓ : KLaunch} {n n' : Nat} {l : Loc} (h : Byte ℓ n l) (h' : Byte ℓ n' l) :
    ∃ q < 4, ∃ q' < 4, n + q = n' + q' :=
  let ⟨q, hq, h⟩ := h; let ⟨q', hq', h'⟩ := h'; ⟨q, hq, q', hq', allocLoc_inj h h'⟩

theorem byte_alloc {ℓ : KLaunch} {n : Nat} {l : Loc} (h : Byte ℓ n l) : ∃ a o : Nat, l = .heap a o :=
  let ⟨_, _, h⟩ := h; let ⟨k, _, _, _, _, h⟩ := allocLoc_byte h; ⟨k, _, h⟩

/-- A parameter's byte is no allocation's. -/
theorem param_byte {ℓ : KLaunch} {n : Nat} {l : Loc} (hl : l ∈ p0 ∨ l ∈ p1 ∨ l ∈ p2 ∨ l ∈ p3) (hb : Byte ℓ n l) :
    False := by
  obtain ⟨a, o, rfl⟩ := byte_alloc hb
  rcases hl with hl | hl | hl | hl <;> simp only [p0, p1, p2, p3, List.mem_map, List.mem_range] at hl <;>
    obtain ⟨j, -, he⟩ := hl <;> cases he

/-- **Two atoms are morally strong**: both `.relaxed.gpu`, generic, of one footprint. -/
theorem atom_ms {I : Ids} [I.One] {E : Type} {X : Exec I E} {L : List I.Loc} {a b : E} {t t' : I.Th} {r r' : I.Rec}
    {u u' : Val}
    (ha : X.ev a = .own t r 0 (.acc ⟨L, .rmw (.strong (.relaxed, .relaxed) .gpu) (.atom (.alu (.add 32)) [1] 4) (some .ret) u⟩))
    (hb : X.ev b = .own t' r' 0 (.acc ⟨L, .rmw (.strong (.relaxed, .relaxed) .gpu) (.atom (.alu (.add 32)) [1] 4) (some .ret) u'⟩)) :
    X.MorallyStrong a b :=
  ⟨.inr ⟨by simp [Exec.scope?, ha, Op.scope?, Exec.ScopeIncludes, Exec.acc?], by simp [Exec.scope?, hb, Op.scope?, Exec.ScopeIncludes, Exec.acc?]⟩,
    (proxy_own ha).trans (proxy_own hb).symm, fun _ _ => ⟨fun l => by simp [Exec.In, Exec.fp, ha, hb, Ev.fp], by simp⟩⟩

section Counter

variable {d : KDecoded} (hd : decodeKernelText text = .ok d) {G B D pin ppart pctr pout : Nat} {allocs : List Alloc}
  (hG : G < 2 ^ 31) (hB : B ≤ 1024) {runs : Th G B D pin ppart pctr pout allocs → List (StepOut Loc)}
  (hrun : ∀ th, ∃ s, Run (((launch G B D pin ppart pctr pout allocs).prog d).env th)
    (((launch G B D pin ppart pctr pout allocs).prog d).env th).start (runs th) s)
  {E : Type} {X : Exec (ids (Th G B D pin ppart pctr pout allocs) Nat Nat Loc) E}
  (hx : ((launch G B D pin ppart pctr pout allocs).prog d).Executes runs X) (hadm : X.Admitted)
  (hℓ : (launch G B D pin ppart pctr pout allocs).Admits d)
include hd hG hB hrun hx hadm hℓ

/-- **An atom**: a thread's event at record 14 that writes is thread 0's atom, of the counter's bytes, its release
fence before it. -/
theorem atom_of {a : E} {t : Th G B D pin ppart pctr pout allocs} {x : Ev Loc} (h : X.ev a = .own t (t, 14) 0 x)
    (hw : X.Writes a) : (t.2 : Nat) = 0 ∧ (runs t)[13]? = some fa ∧ (∃ ls m, (runs t)[12]? = some (stw ls m) ∧
      ((launch G B D pin ppart pctr pout allocs).env d t.1 t.2).bytes (.sp .global) 4 4 (addr ppart t.1) = some ls) ∧
      ∃ la u, (runs t)[14]? = some (atm la u) ∧
      atm la u = ⟨[[x]], []⟩ ∧
      ((launch G B D pin ppart pctr pout allocs).env d t.1 t.2).bytes (.sp .global) 4 4 pctr = some la := by
  have hpp := ptr_lt hd hℓ
  rcases ev_shape hd hG hB hrun hx hadm hpp a with hi | ⟨t', i, x', h', hr, hs⟩
  · exact absurd hi (not_init_own h)
  rw [h] at h'
  obtain ⟨rfl, h2, -, rfl⟩ := Event.own.inj h'
  obtain ⟨-, rfl⟩ := Prod.mk.inj h2
  rcases hs with hs | ⟨h6, -⟩ | ⟨h7, -⟩ | ⟨h8, -⟩ | ⟨h9, -⟩ | ⟨h0, ⟨h13, -⟩ | ⟨h15, -⟩ | ⟨h16, -⟩ |
    ⟨-, h16, h15, la, u, hs, hb⟩ | ⟨h18, -⟩ | ⟨hlt, -⟩⟩
  all_goals try omega
  · simp only [ex, StepOut.mk.injEq, List.cons.injEq, and_true] at hs
    subst hs
    simp [Exec.Writes, Exec.acc?, h] at hw
  · rw [Nat.mod_eq_of_lt hpp.2.2.1] at hb
    exact ⟨h0, h16, h15, la, u, by rw [hr, hs], hs.symm, hb⟩

/-- The counter's bytes, for every thread. -/
theorem ctr_bytes {L : List Loc}
    (hL : ((launch G B D pin ppart pctr pout allocs).env d 0 0).bytes (.sp .global) 4 4 pctr = some L)
    (t : Th G B D pin ppart pctr pout allocs) {la : List Loc}
    (h : ((launch G B D pin ppart pctr pout allocs).env d t.1 t.2).bytes (.sp .global) 4 4 pctr = some la) : la = L := by
  rw [bytes_global (KDecoded.is_of decoded hd) _ t.1 t.2 0 0, hL] at h
  exact (Option.some.inj h).symm

/-- **An atom's event**: thread `t`'s `atom.relaxed.gpu.global.add.u32` of the counter's bytes. -/
theorem atom_ev {L : List Loc}
    (hL : ((launch G B D pin ppart pctr pout allocs).env d 0 0).bytes (.sp .global) 4 4 pctr = some L) {a : E}
    {t : Th G B D pin ppart pctr pout allocs} {x : Ev Loc} (h : X.ev a = .own t (t, 14) 0 x) (hw : X.Writes a) :
    ∃ u, X.ev a = .own t (t, 14) 0 (.acc ⟨L, .rmw (.strong (.relaxed, .relaxed) .gpu) (.atom (.alu (.add 32)) [1] 4) (some .ret) u⟩) := by
  obtain ⟨-, -, -, la, u, -, hs, hb⟩ := atom_of hd hG hB hrun hx hadm hℓ h hw
  obtain rfl := ctr_bytes hd hG hB hrun hx hadm hℓ hL t hb
  simp only [atm, StepOut.mk.injEq, List.cons.injEq, and_true] at hs
  exact ⟨u, hs ▸ h⟩

variable (hdis : Apart G pin ppart pctr pout) (h1 : Words allocs ppart G) {L : List Loc}
  (hL : ((launch G B D pin ppart pctr pout allocs).env d 0 0).bytes (.sp .global) 4 4 pctr = some L)
include hdis h1 hL

/-- **A write of the counter's bytes** is an initial value or an atom: the partials and `out` lie apart (`Apart`). -/
theorem writes_ctr {w : E} {l : Loc} (hw : X.Writes w) (hi : ¬X.IsInit w) (hl : X.In w l) (hlL : l ∈ L) :
    ∃ t x, X.ev w = .own t (t, 14) 0 x := by
  have hD := KDecoded.is_of decoded hd
  have hpp := ptr_lt hd hℓ
  simp only [Apart, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    List.Pairwise.nil, and_true] at hdis
  rcases ev_shape hd hG hB hrun hx hadm hpp w with hi' | ⟨t, i, x, h, hr, hs⟩
  · exact absurd hi' hi
  have hc := cta_lt t
  have hlx : l ∈ x.fp := by simpa [Exec.In, Exec.fp, h] using hl
  rcases hs with hs | ⟨-, v, hs⟩ | ⟨-, v, hs⟩ | ⟨-, v, hs⟩ | ⟨-, v, hs⟩ | ⟨h0, ⟨-, ls, v, hs, hb⟩ |
    ⟨-, ls, m, hs, hb⟩ | ⟨-, hs⟩ | ⟨rfl, -⟩ | ⟨-, hs⟩ | ⟨-, -, ⟨j, ls, y, hs, hb, hj⟩ | ⟨-, lo, f, hs, hb⟩⟩⟩
  all_goals try exact ⟨t, x, h⟩
  all_goals simp only [ex, ldx, stw, fa, fq, StepOut.mk.injEq, List.cons.injEq, and_true] at hs
  all_goals subst hs
  all_goals try (simp [Exec.Writes, Exec.acc?, h, Op.writes] at hw; done)
  · obtain ⟨j, hj, j', hj', he⟩ := bytes_meet hD _ hb hL hlx hlL
    rw [addr_words hℓ h1 hc (by omega)] at he
    omega
  · rw [Nat.mod_eq_of_lt hpp.2.2.2] at hb
    obtain ⟨j, hj, j', hj', he⟩ := bytes_meet hD _ hb hL hlx hlL
    omega

/-- **Each atom reads a number**: a read none of whose sources writes an object's state returns one (`rv_num`); the
counter's bytes start as numbers or leftover contents (`KLaunch.init_byte_obj`), and an earlier atom, coherence-before it
(`RmwAfterSource`), wrote its update of a number (by strong induction on the atoms coherence-before). -/
theorem atom_num {A : Finset E} (hA : ∀ a, a ∈ A ↔ ∃ t x, X.ev a = .own t (t, 14) 0 x ∧ X.Writes a) :
    ∀ a ∈ A, ∃ n, X.rv a = .num n := by
  classical
  have hD := KDecoded.is_of decoded hd
  obtain ⟨l0, hl0⟩ := List.exists_mem_of_ne_nil L fun h => by simpa [h] using bytes_length hL
  -- an atom's facts
  have hat : ∀ a ∈ A, ∃ t u, X.ev a = .own t (t, 14) 0
      (.acc ⟨L, .rmw (.strong (.relaxed, .relaxed) .gpu) (.atom (.alu (.add 32)) [1] 4) (some .ret) u⟩) := fun a ha =>
    let ⟨t, _, h, hw⟩ := (hA a).1 ha; ⟨t, atom_ev hd hG hB hrun hx hadm hℓ hL h hw⟩
  suffices H : ∀ m, ∀ a ∈ A, (A.filter (X.co · a)).card = m → ∃ n, X.rv a = .num n from fun a ha => H _ a ha rfl
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro a ha hm
  obtain ⟨t, u, h⟩ := hat a ha
  have hrd : X.Reads a := by simp [Exec.Reads, Exec.acc?, h, Op.reads]
  have hwa : X.Writes a := by simp [Exec.Writes, Exec.acc?, h, Op.writes]
  refine rv_num hadm hrd fun w l hrf => ?_
  obtain ⟨hw, -, hwl, hal⟩ := hadm.wf.rf_wf w l a hrf
  have hlL : l ∈ L := by simpa [Exec.In, Exec.fp, h, Ev.fp] using hal
  by_cases hwi : X.IsInit w
  · obtain ⟨l', v, hv⟩ := hwi
    have : l = l' := by simpa [Exec.In, Exec.fp, hv] using hwl
    subst this
    obtain ⟨j, -, hj⟩ := bytes_loc hD _ hL hlL
    obtain ⟨k, Al, -, -, -, rfl⟩ := allocLoc_byte hj
    rw [Exec.wv, hv, hx.initial_value hv]
    exact KLaunch.init_byte_obj (launch G B D pin ppart pctr pout allocs) d
      (l := .heap k (pctr + j - Al.base)) (p := none) rfl
  obtain ⟨t', x', hw', hww⟩ : ∃ t x, X.ev w = .own t (t, 14) 0 x ∧ X.Writes w :=
    let ⟨t, x, h⟩ := writes_ctr hd hG hB hrun hx hadm hℓ hdis h1 hL hw hwi hwl hlL; ⟨t, x, h, hw⟩
  have hwA : w ∈ A := (hA w).2 ⟨t', x', hw', hww⟩
  have hco : X.co w a := (hadm.rmw_source hrf hwa).1
  obtain ⟨tw, uw, hw''⟩ := hat w hwA
  have hsub : A.filter (X.co · w) ⊂ A.filter (X.co · a) := by
    refine ⟨fun b hb => ?_, fun hsup => hadm.wf.co_irrefl w (Finset.mem_filter.1 (hsup (Finset.mem_filter.2 ⟨hwA, hco⟩))).2⟩
    obtain ⟨hbA, hbw⟩ := Finset.mem_filter.1 hb
    obtain ⟨tb, ub, hb'⟩ := hat b hbA
    exact Finset.mem_filter.2 ⟨hbA, hadm.wf.co_trans b w a hbw hco ⟨l0, by simp [Exec.In, Exec.fp, hb', Ev.fp, hl0],
      by simp [Exec.In, Exec.fp, h, Ev.fp, hl0]⟩⟩
  obtain ⟨n, hn⟩ := ih _ (hm ▸ Finset.card_lt_card hsub) w hwA rfl
  simp only [Exec.rv, hw'', Op.rv?, Option.getD_some, Exec.acc?, Op.mapR, Option.bind_some, Option.bind_none, Option.getD_none] at hn
  subst hn
  simp [Exec.wv, hw'', Upd.eval, Val.obj, Exec.acc?]

/-- **The counter is a counted footprint** (`CountedFp`): `L` its bytes as thread `(0, 0)` names them (every thread
names the same, `bytes_global`; `ctr_L` gives them from `Words`). A non-initial write of them is one of the atoms `A`
(`writes_ctr`; `CountedFp` would also allow writes after every atom), each of footprint `L` and `.relaxed.gpu`, so
morally strong with each other, each reading a number (`atom_num`), so writing one. -/
theorem counted {A : Finset E}
    (hA : ∀ a, a ∈ A ↔ ∃ t x, X.ev a = .own t (t, 14) 0 x ∧ X.Writes a) : X.CountedFp L A := by
  have hat : ∀ a ∈ A, ∃ t u, X.ev a = .own t (t, 14) 0
      (.acc ⟨L, .rmw (.strong (.relaxed, .relaxed) .gpu) (.atom (.alu (.add 32)) [1] 4) (some .ret) u⟩) := fun a ha =>
    let ⟨t, _, h, hw⟩ := (hA a).1 ha; ⟨t, atom_ev hd hG hB hrun hx hadm hℓ hL h hw⟩
  have hk : ∀ l ∈ L, (X.space l).bits = 8 := fun l hl => by
    obtain ⟨j, -, hj⟩ := bytes_loc (KDecoded.is_of decoded hd) _ hL hl
    obtain ⟨k, Al, -, -, -, rfl⟩ := allocLoc_byte hj
    rw [hx.space]; rfl
  refine ⟨fun h => by simpa [h] using bytes_length hL, fun w l hw hlL hl => ?_, fun a ha => ?_, fun a ha b hb => ?_,
    ⟨8, hk⟩, fun a ha m hm => ?_⟩
  · by_cases hwi : X.IsInit w
    · exact .inl hwi
    obtain ⟨t, x, h⟩ := writes_ctr hd hG hB hrun hx hadm hℓ hdis h1 hL hw hwi hl hlL
    exact .inr (.inl ((hA w).2 ⟨t, x, h, hw⟩))
  · obtain ⟨t, u, h⟩ := hat a ha
    obtain ⟨n, hn⟩ := atom_num hd hG hB hrun hx hadm hℓ hdis h1 hL hA a ha
    simp only [Exec.rv, h, Op.rv?, Option.getD_some, Exec.acc?, Op.mapR, Option.bind_some, Option.bind_none, Option.getD_none] at hn
    subst hn
    refine ⟨by simp [Exec.Reads, Exec.acc?, h, Op.reads], by simp [Exec.Writes, Exec.acc?, h, Op.writes],
      by simp [Exec.fp, h, Ev.fp], not_init_own h, by simp [Exec.wv, h, Upd.eval, Exec.acc?]⟩
  · obtain ⟨t, u, h⟩ := hat a ha
    obtain ⟨t', u', h'⟩ := hat b hb
    exact .inl (atom_ms h h')
  · obtain ⟨t, u, h⟩ := hat a ha
    rw [width_sum hk, bytes_length hL]
    cases u <;> simp [Exec.wv, h, Exec.acc?, Upd.eval] at hm
    rw [← hm]; exact Nat.mod_lt _ (by decide)

end Counter

/-! ## The hand-off -/

section Facts

open Classical

variable {d : KDecoded} (hd : decodeKernelText text = .ok d) {G B D pin ppart pctr pout : Nat} {allocs : List Alloc}
  (hG : G < 2 ^ 31) (hB : B ≤ 1024) {runs : Th G B D pin ppart pctr pout allocs → List (StepOut Loc)}
  (hrun : ∀ th, ∃ s, Run (((launch G B D pin ppart pctr pout allocs).prog d).env th)
    (((launch G B D pin ppart pctr pout allocs).prog d).env th).start (runs th) s)
  {E : Type} {X : Exec (ids (Th G B D pin ppart pctr pout allocs) Nat Nat Loc) E}
  (hx : ((launch G B D pin ppart pctr pout allocs).prog d).Executes runs X) (hadm : X.Admitted)
  (hℓ : (launch G B D pin ppart pctr pout allocs).Admits d)
include hd hG hB hrun hx hadm hℓ

/-- **The atoms**, at most one per CTA: each is its CTA's thread 0's (`atom_of`), one per thread (`EvShape.acc_unique`). -/
theorem atoms : ∃ A : Finset E, (∀ a, a ∈ A ↔ ∃ t x, X.ev a = .own t (t, 14) 0 x ∧ X.Writes a) ∧ A.card ≤ G := by
  classical
  obtain ⟨A, hA, hcard⟩ := arrivals (fun t a => ∃ x, X.ev a = .own t (t, 14) 0 x ∧ X.Writes a)
    (fun t e e' ⟨_, he, _⟩ ⟨_, he', _⟩ => (glob_shape hd hG hB hrun).eq_of hx.upTo he he' fun h h' => h.2.1.trans h'.2.1.symm)
  refine ⟨A, hA, hcard.trans ?_⟩
  have hinj : Set.InjOn (fun t : Th G B D pin ppart pctr pout allocs => (t.1 : Nat))
      (Finset.univ.filter fun t => ∃ e, ∃ x, X.ev e = .own t (t, 14) 0 x ∧ X.Writes e) := by
    intro t ht t' ht' he
    obtain ⟨e, x, h, hw⟩ := (Finset.mem_filter.1 ht).2
    obtain ⟨e', x', h', hw'⟩ := (Finset.mem_filter.1 ht').2
    have h0 := (atom_of hd hG hB hrun hx hadm hℓ h hw).1
    have h0' := (atom_of hd hG hB hrun hx hadm hℓ h' hw').1
    exact Prod.ext (Fin.ext he) (Fin.ext (h0.trans h0'.symm))
  calc _ ≤ (Finset.range G).card :=
        Finset.card_le_card_of_injOn _ (by intro t _; exact Finset.mem_range.2 (cta_lt t)) hinj
    _ = G := Finset.card_range G

/-- **A thread's event** is an exit, a fence, or an access: a plain load or store, or the counter's atom at record
17. -/
theorem ev_kind {e : E} {t : Th G B D pin ppart pctr pout allocs} {r : Th G B D pin ppart pctr pout allocs × Nat} {k : Nat}
    {x : Ev Loc} (h : X.ev e = .own t r k x) :
    x = .exit ∨ (∃ f, x = .fence f) ∨ ∃ fp, (∃ v, x = .acc ⟨fp, .read .weak .ret v⟩) ∨
      (∃ n, x = .acc ⟨fp, .write .weak n⟩) ∨
      ∃ v, x = .acc ⟨fp, .rmw (.strong (.relaxed, .relaxed) .gpu) (.atom (.alu (.add 32)) [1] 4) (some .ret) v⟩ ∧ r.2 = 14 := by
  rcases ev_shape hd hG hB hrun hx hadm (ptr_lt hd hℓ) e with hi | ⟨t', i, x', h', -, hs⟩
  · exact absurd hi (not_init_own h)
  rw [h] at h'
  obtain ⟨-, rfl, -, rfl⟩ := Event.own.inj h'
  rcases hs with hs | ⟨-, v, hs⟩ | ⟨-, v, hs⟩ | ⟨-, v, hs⟩ | ⟨-, v, hs⟩ | ⟨-, ⟨-, ls, v, hs, -⟩ |
    ⟨-, ls, m, hs, -⟩ | ⟨-, hs⟩ | ⟨rfl, -, -, la, u, hs, -⟩ | ⟨-, hs⟩ |
    ⟨-, -, ⟨j, ls, y, hs, -, -⟩ | ⟨-, lo, f, hs, -⟩⟩⟩
  all_goals simp only [ex, ldx, stw, fa, fq, atm, StepOut.mk.injEq, List.cons.injEq, and_true] at hs
  all_goals subst hs
  all_goals first
    | exact .inl rfl
    | exact .inr (.inl ⟨_, rfl⟩)
    | exact .inr (.inr ⟨_, .inl ⟨_, rfl⟩⟩)
    | exact .inr (.inr ⟨_, .inr (.inl ⟨_, rfl⟩)⟩)
    | exact .inr (.inr ⟨_, .inr (.inr ⟨_, rfl, rfl⟩)⟩)

/-- Every event of a thread is the thread's own: no unit's work. -/
theorem no_unit (e : E) {i : E} {b} : X.ev e ≠ .unit i b := fun h => by
  rcases (glob_shape hd hG hB hrun).ev_cases hx.upTo (th_units hd hG hB hrun) e with ⟨l, h'⟩ | ⟨t, i', _, _, x, h', rfl, rfl, -, -⟩ <;> rw [h] at h' <;> cases h'

/-- An access with a byte reads or writes. -/
theorem in_mem {e : E} {l : Loc} (hl : X.In e l) (hi : ¬X.IsInit e) : X.IsMemOp e := by
  rcases (glob_shape hd hG hB hrun).ev_cases hx.upTo (th_units hd hG hB hrun) e with ⟨l0, hi0⟩ | ⟨t, i, _, _, x, h, rfl, rfl, -, -⟩
  · exact absurd ⟨l0, _, hi0⟩ hi
  rcases ev_kind hd hG hB hrun hx hadm hℓ h with rfl | ⟨f, rfl⟩ | ⟨fp, ⟨v, rfl⟩ | ⟨n, rfl⟩ | ⟨v, rfl, -⟩⟩
  · simp [Exec.In, Exec.fp, h, Ev.fp] at hl
  · simp [Exec.In, Exec.fp, h, Ev.fp] at hl
  · exact .inl (by simp [Exec.Reads, Exec.acc?, h, Op.reads])
  · exact .inr (by simp [Exec.Writes, Exec.acc?, h, Op.writes])
  · exact .inl (by simp [Exec.Reads, Exec.acc?, h, Op.reads])

/-- **No phase window**: the one read-modify-write is the counter's atom, no mbarrier update. -/
theorem no_window : ¬X.UnwaitedPhase := by
  rintro ⟨a, hu, -⟩
  rcases (glob_shape hd hG hB hrun).ev_cases hx.upTo (th_units hd hG hB hrun) a with ⟨l, h⟩ | ⟨t, i, _, _, x, h, rfl, rfl, -, -⟩
  · simp [Exec.mbUpdate, Exec.upd?, h, Exec.acc?] at hu
  rcases ev_kind hd hG hB hrun hx hadm hℓ h with rfl | ⟨f, rfl⟩ | ⟨fp, ⟨v, rfl⟩ | ⟨n, rfl⟩ | ⟨v, rfl, -⟩⟩
  all_goals simp [Exec.mbUpdate, Exec.upd?, h, Exec.acc?] at hu

/-- **No `ld.global.nc`.** -/
theorem no_nc {e : E} {t : Th G B D pin ppart pctr pout allocs} {r : Th G B D pin ppart pctr pout allocs × Nat} {k : Nat}
    {fp : List Loc} {v : Val} : X.ev e ≠ .own t r k (.acc ⟨fp, .nc v⟩) := fun h => by
  rcases ev_kind hd hG hB hrun hx hadm hℓ h with h' | ⟨f, h'⟩ | ⟨fp', ⟨v', h'⟩ | ⟨n, h'⟩ | ⟨v', h', -⟩⟩ <;> cases h'

/-- **A partial is the loaded word**: in a run ending at line 33 (`ann`), thread 0's partial store (record 12) writes
the number its load of input word `c` (record 10) read (`Arr`'s `Loaded`). -/
theorem partial_load (h0 : Words allocs pin G) {t : Th G B D pin ppart pctr pout allocs} {st : E} {ls : List Loc}
    {m : Nat} (ht0 : (t.2 : Nat) = 0)
    (hend : ∃ s, ann ((launch G B D pin ppart pctr pout allocs).env d t.1 t.2) t.1 t.2 G 33 s (runs t))
    (hst : X.ev st = .own t (t, 12) 0 (.acc ⟨ls, .write .weak m⟩)) :
    ∃ ld ls' x n, X.ev ld = .own t (t, 10) 0 (.acc ⟨ls', .read .weak .ret x⟩) ∧
      ((launch G B D pin ppart pctr pout allocs).env d t.1 t.2).bytes (.sp .global) 4 4 (pin + 4 * t.1) = some ls' ∧
      Loaded 4 x n ∧ m = n % 2 ^ (8 * 4) := by
  have hpp := ptr_lt hd hℓ
  obtain ⟨s, hA⟩ := hend
  simp only [ann] at hA
  rcases hA with ⟨hne, -⟩ | ⟨-, w0, w1, w2, w3, n0, n1, n2, n3, ls0, x, m0, ls1, la, u, k, hP, hAr, -, -, hrs⟩ |
    ⟨-, w0, w1, w2, w3, n0, n1, n2, n3, ls0, x, m0, ls1, la, u, k, f, xs, lo, hP, hAr, -, -, -, -, -, -, -, hrs⟩
  · exact absurd ht0 hne
  all_goals
    obtain ⟨rfl, -, -, -⟩ := par_eq hd hG hB hx (Prog.runs_later hrun) hadm hpp (t := t) (by rw [hrs]; exact List.prefix_append _ _) hP
    obtain ⟨hb0, hx0, -, -⟩ := hAr
    obtain ⟨ld, hld⟩ := hx.own_event (ownAt_of_mem (mem_positions (i := 10) (x := .acc ⟨ls0, .read .weak .ret x⟩)
      (by rw [hrs]; rfl)))
    obtain ⟨st', hst'⟩ := hx.own_event (ownAt_of_mem (mem_positions (i := 12)
      (x := .acc ⟨ls1, .write .weak (m0 % 2 ^ (8 * 4))⟩) (by rw [hrs]; rfl)))
    obtain rfl := (glob_shape hd hG hB hrun).acc_unique hx.upTo hst hst'
    rw [hst] at hst'
    simp only [Event.own.injEq, Ev.acc.injEq, Access.mk.injEq, Op.write.injEq, true_and] at hst'
    rw [addr_words hℓ h0 (cta_lt t) (by omega)] at hb0
    exact ⟨ld, ls0, x, m0, hld, hb0, hx0, hst'.2⟩

variable (hdis : Apart G pin ppart pctr pout) (h1 : Words allocs ppart G) {L : List Loc}
  (hL : ((launch G B D pin ppart pctr pout allocs).env d 0 0).bytes (.sp .global) 4 4 pctr = some L)
  (hz : Zero (launch G B D pin ppart pctr pout allocs) d pctr)
include hdis h1 hL hz

/-- **An atom reads its count**: the number of atoms coherence-before it, from the zeroed counter (`count`). -/
theorem atom_count {A : Finset E} (hA : ∀ a, a ∈ A ↔ ∃ t x, X.ev a = .own t (t, 14) 0 x ∧ X.Writes a) :
    ∀ a ∈ A, ∃ n, X.rv a = .num n ∧ n % 2 ^ 32 = (A.filter (X.co · a)).card % 2 ^ 32 := by
  classical
  have hD := KDecoded.is_of decoded hd
  have hlen : L.length = 4 := bytes_length hL
  have hc := counted hd hG hB hrun hx hadm hℓ hdis h1 hL hA
  refine hc.count hadm (P := fun S v => ∃ n, v = .num n ∧ n % 2 ^ 32 = S.card % 2 ^ 32) (fun a ha hsrc => ?_)
    (fun a ha hP => ?_)
  · obtain ⟨t, x, h, hw⟩ := (hA a).1 ha
    obtain ⟨u, h⟩ := atom_ev hd hG hB hrun hx hadm hℓ hL h hw
    obtain ⟨y, hy, hy0⟩ := rv_of_inits hadm (by simp [Exec.Reads, Exec.acc?, h, Op.reads])
      (fp := L) (by simp [Exec.fp, h, Ev.fp]) 0 (fun w l hrf => hsrc l w hrf) (fun i l v w hl hw' => by
        obtain ⟨j, hj, hjl⟩ := bytes_loc hD _ hL (List.mem_of_getElem? hl)
        rw [hx.initial_value hw']
        exact (hz j hj l hjl).trans (by simp))
      (fun l hl => by obtain ⟨j, hj, hjl⟩ := bytes_loc hD _ hL hl; rw [hx.space]; exact init_num_bits (launch G B D pin ppart pctr pout allocs) d (hz j hj l hjl))
    refine ⟨y, hy, ?_⟩
    rw [hlen] at hy0
    simpa using hy0
  · obtain ⟨n, hn, hmod⟩ := hP
    obtain ⟨t, x, h, hw⟩ := (hA a).1 ha
    obtain ⟨u, h⟩ := atom_ev hd hG hB hrun hx hadm hℓ hL h hw
    have hna : a ∉ A.filter (X.co · a) := fun hm => hadm.wf.co_irrefl a (Finset.mem_filter.1 hm).2
    simp only [Exec.rv, h, Op.rv?, Option.getD_some, Exec.acc?, Op.mapR, Option.bind_some, Option.bind_none, Option.getD_none] at hn
    subst hn
    refine ⟨(n % 2 ^ 32 + 1) % 2 ^ 32, by simp [Exec.wv, h, Upd.eval, AtomOp.apply, AluOp.apply, Exec.acc?], ?_⟩
    rw [Finset.card_insert_of_notMem hna]
    omega

/-- **The last arriver**: an atom that read `%nctaid.x − 1` (`last k G = 0`) has every other atom coherence-before it,
and there are `G` atoms, one per CTA. -/
theorem last_all {A : Finset E} (hA : ∀ a, a ∈ A ↔ ∃ t x, X.ev a = .own t (t, 14) 0 x ∧ X.Writes a) {b : E}
    (hb : b ∈ A) {k : Nat} (hk : Loaded 4 (X.rv b) k) (hlast : last k G = 0) :
    A.card = G ∧ A.filter (X.co · b) = A.erase b := by
  classical
  obtain ⟨n, hn, hmod⟩ := atom_count hd hG hB hrun hx hadm hℓ hdis h1 hL hz hA b hb
  rw [hn] at hk
  simp only [Loaded] at hk
  have hG0 := (KLaunch.line_shape hℓ).1
  have hk' := last_eq hlast hG0 (by omega)
  have hlt := CountedFp.card_lt hadm hb
  obtain ⟨A', hA', hcard⟩ := atoms hd hG hB hrun hx hadm hℓ
  obtain rfl : A' = A := Finset.ext fun a => (hA' a).trans (hA a).symm
  have hcb : (A'.filter (X.co · b)).card = G - 1 := by omega
  have hAc : A'.card = G := by omega
  refine ⟨hAc, Finset.eq_of_subset_of_card_le (fun a ha => ?_) ?_⟩
  · obtain ⟨haA, hab⟩ := Finset.mem_filter.1 ha
    exact Finset.mem_erase.2 ⟨fun e => hadm.wf.co_irrefl b (e ▸ hab), haA⟩
  · rw [Finset.card_erase_of_mem hb]; omega

/-- **Each CTA's partial store is caused before the last arriver's accesses after its acquire fence**: the last
arriver's atom has every other atom coherence-before it (`last_all`), CTA `j`'s among them; CTA `j`'s store,
base-before its `fence.acq_rel.gpu`, the release side of its atom, is caused before what follows the last arriver's
`fence.acquire.gpu`, the acquire side of its own atom (`CountedFp.publish`), or by program order where the last arriver
is CTA `j`'s. -/
theorem partial_cause {ld : E} {tc : Th G B D pin ppart pctr pout allocs} {i : Nat} {fl : List Loc} {ac : Op Empty .thread}
    (hld : X.ev ld = .own tc (tc, i) 0 (.acc ⟨fl, ac⟩)) (plain : X.tcgen05 ld = false) (hi : 15 < i)
    (hlast : Last (runs tc) G) {j : Nat} (hj : j < G) :
    ∃ st tj ls m, (tj.1 : Nat) = j ∧ (tj.2 : Nat) = 0 ∧
      X.ev st = .own tj (tj, 12) 0 (.acc ⟨ls, .write .weak (m % 2 ^ (8 * 4))⟩) ∧
      ((launch G B D pin ppart pctr pout allocs).env d tj.1 tj.2).bytes (.sp .global) 4 4 (addr ppart j) = some ls ∧
      X.Cause st ld := by
  classical
  have hro : X.ro = fun a b => a.1 = b.1 ∧ a.2 < b.2 := by obtain ⟨-, -, -, -, hro, -⟩ := hx; exact hro
  obtain ⟨la, u, k, h16, h17, h18, hk, hlk⟩ := hlast
  obtain ⟨b, hb⟩ := hx.own_event (ownAt_of_mem (mem_positions
    (x := .acc ⟨la, .rmw (.strong (.relaxed, .relaxed) .gpu) (.atom (.alu (.add 32)) [1] 4) (some .ret) u⟩) h17))
  obtain ⟨y, hy⟩ := hx.own_event (ownAt_of_mem (mem_positions (x := .fence (.thread .acquire .gpu)) h18))
  have hbw : X.Writes b := by simp [Exec.Writes, Exec.acc?, hb, Op.writes]
  obtain ⟨A, hA, -⟩ := atoms hd hG hB hrun hx hadm hℓ
  have hbA : b ∈ A := (hA b).2 ⟨tc, _, hb, hbw⟩
  obtain ⟨u', hb'⟩ := atom_ev hd hG hB hrun hx hadm hℓ hL hb hbw
  have hrv : X.rv b = u := by simp [Exec.rv, hb, Op.rv?, Exec.acc?]
  obtain ⟨hAc, herase⟩ := last_all hd hG hB hrun hx hadm hℓ hdis h1 hL hz hA hbA (k := k) (by rw [hrv]; exact hk) hlk
  -- CTA `j`'s atom: the atoms are `G`, of distinct CTAs
  obtain ⟨a, haA, tj, hj1, xa, ha⟩ : ∃ a ∈ A, ∃ tj : Th G B D pin ppart pctr pout allocs, (tj.1 : Nat) = j ∧
      ∃ x, X.ev a = .own tj (tj, 14) 0 x := by
    by_contra hno
    push Not at hno
    let f : E → Nat := fun a => match X.ev a with | .own t _ _ _ => (t.1 : Nat) | _ => G
    have hf : ∀ a ∈ A, f a ∈ (Finset.range G).erase j := fun a ha => by
      obtain ⟨t, x, h, -⟩ := (hA a).1 ha
      have hfa : f a = t.1 := by simp only [f, h]
      rw [hfa]
      exact Finset.mem_erase.2 ⟨fun e => hno a ha t e x h, Finset.mem_range.2 (cta_lt t)⟩
    have hinj : Set.InjOn f A := by
      intro a ha a' ha' he
      obtain ⟨t, x, h, hw⟩ := (hA a).1 ha
      obtain ⟨t', x', h', hw'⟩ := (hA a').1 ha'
      have he' : (t.1 : Nat) = t'.1 := by simpa only [f, h, h'] using he
      obtain rfl : t = t' := Prod.ext (Fin.ext he') (Fin.ext (((atom_of hd hG hB hrun hx hadm hℓ h hw).1).trans
        ((atom_of hd hG hB hrun hx hadm hℓ h' hw').1).symm))
      exact (glob_shape hd hG hB hrun).eq_of hx.upTo h h' fun h h' => h.2.1.trans h'.2.1.symm
    have := Finset.card_le_card_of_injOn f (by intro a ha; exact hf a ha) hinj
    rw [Finset.card_erase_of_mem (Finset.mem_range.2 hj), Finset.card_range] at this
    omega
  have haw : X.Writes a := by obtain ⟨_, _, _, hw⟩ := (hA a).1 haA; exact hw
  obtain ⟨h0j, h16j, ⟨ls, m, h15j, hls⟩, -⟩ := atom_of hd hG hB hrun hx hadm hℓ ha haw
  obtain ⟨ua, ha'⟩ := atom_ev hd hG hB hrun hx hadm hℓ hL ha haw
  obtain ⟨st, hst⟩ := hx.own_event (ownAt_of_mem (mem_positions (x := .acc ⟨ls, .write .weak (m % 2 ^ (8 * 4))⟩) h15j))
  refine ⟨st, tj, ls, m, hj1, h0j, hst, hj1 ▸ hls, ?_⟩
  by_cases hab : a = b
  · subst hab
    rw [ha'] at hb'
    obtain ⟨rfl, -⟩ := Event.own.inj hb'
    exact cause_of_po hro hst hld (.inl (by omega))
  have hm : a ∈ A.filter (X.co · b) := herase ▸ Finset.mem_erase.2 ⟨hab, haA⟩
  have hco : X.co a b := (Finset.mem_filter.1 hm).2
  obtain ⟨fj, hfj⟩ := hx.own_event (ownAt_of_mem (mem_positions (x := .fence (.thread .acqRel .gpu)) h16j))
  have hc := counted hd hG hB hrun hx hadm hℓ hdis h1 hL hA
  refine hc.publish hadm haA hbA hco (atom_ms ha' hb') (x := fj) (y := y)
    ⟨by simp [Exec.rel, hfj], .inr ⟨by simp [Exec.strong, Exec.scope?, ha', Op.scope?, Exec.acc?],
      .inl ⟨Prog.po_own hro hfj ha' (.inl (by norm_num)), .inl (by simp [Exec.Writes, Exec.acc?, hfj])⟩⟩⟩
    ⟨heads_own hb' (by simp [Op.readOp, Upd.obj]) (by simp [Op.query]),
      by simp [Exec.acq, hy],
      .inr ⟨by simp [Exec.strong, Exec.scope?, hb', Op.scope?, Exec.acc?], Prog.po_own hro hb' hy (.inl (by norm_num)),
        .inl (by simp [Exec.Reads, Exec.acc?, hy])⟩⟩
    ⟨.inr ⟨by simp [Exec.scope?, hfj, Exec.ScopeIncludes],
      by simp [Exec.scope?, hy, Exec.ScopeIncludes]⟩, (proxy_own hfj).trans (proxy_own hy).symm,
      fun hm _ => absurd hm (by simp [Exec.IsMemOp, Exec.Reads, Exec.Writes, Exec.acc?, hfj])⟩
    (fun e => by subst e; rw [hfj] at hy; simp at hy)
    (by simp [Exec.IsRestrictedFence, hfj]) (by simp [Exec.IsRestrictedFence, hy])
    (.inr (CausalPo.base (CausalPo.ordinary (Prog.po_own hro hst hfj (.inl (by norm_num))) (by simp [Exec.tcgen05, hst])
      (by simp [Exec.tcgen05, hfj]))))
    (.inr (CausalPo.base (CausalPo.ordinary (Prog.po_own hro hy hld (.inl hi)) (by simp [Exec.tcgen05, hy]) plain)))
    (proxy_own hst) (proxy_own hld)

/-- The last arriver's atom: its thread's at record 14, every other atom coherence-before it (`last_all`). -/
theorem last_atom {A : Finset E} (hA : ∀ a, a ∈ A ↔ ∃ t x, X.ev a = .own t (t, 14) 0 x ∧ X.Writes a)
    {t : Th G B D pin ppart pctr pout allocs} (hlast : Last (runs t) G) :
    ∃ b u, X.ev b = .own t (t, 14) 0
      (.acc ⟨L, .rmw (.strong (.relaxed, .relaxed) .gpu) (.atom (.alu (.add 32)) [1] 4) (some .ret) u⟩) ∧ b ∈ A ∧
      A.card = G ∧ A.filter (X.co · b) = A.erase b := by
  obtain ⟨la, u, k, -, h17, -, hk, hlk⟩ := hlast
  obtain ⟨b, hb⟩ := hx.own_event (ownAt_of_mem (mem_positions
    (x := .acc ⟨la, .rmw (.strong (.relaxed, .relaxed) .gpu) (.atom (.alu (.add 32)) [1] 4) (some .ret) u⟩) h17))
  have hbw : X.Writes b := by simp [Exec.Writes, Exec.acc?, hb, Op.writes]
  have hbA : b ∈ A := (hA b).2 ⟨t, _, hb, hbw⟩
  obtain ⟨u', hb'⟩ := atom_ev hd hG hB hrun hx hadm hℓ hL hb hbw
  have hrv : X.rv b = u := by simp [Exec.rv, hb, Op.rv?, Exec.acc?]
  obtain ⟨hAc, herase⟩ := last_all hd hG hB hrun hx hadm hℓ hdis h1 hL hz hA hbA (k := k) (by rw [hrv]; exact hk) hlk
  exact ⟨b, u', hb', hbA, hAc, herase⟩

/-- **One `out` store**: two are the last arriver's, whose atom is the one reading `G − 1` (`card_inj`). -/
theorem out_one {w w' : E} {t t' : Th G B D pin ppart pctr pout allocs} {x x' : Ev Loc}
    (hw : X.ev w = .own t (t, 24 + 8 * G) 0 x) (hlast : Last (runs t) G)
    (hw' : X.ev w' = .own t' (t', 24 + 8 * G) 0 x') (hlast' : Last (runs t') G) : w = w' := by
  classical
  obtain ⟨A, hA, -⟩ := atoms hd hG hB hrun hx hadm hℓ
  have hc := counted hd hG hB hrun hx hadm hℓ hdis h1 hL hA
  obtain ⟨b, u, hb, hbA, -, herase⟩ := last_atom hd hG hB hrun hx hadm hℓ hdis h1 hL hz hA hlast
  obtain ⟨b', u', hb', hbA', -, herase'⟩ := last_atom hd hG hB hrun hx hadm hℓ hdis h1 hL hz hA hlast'
  obtain rfl := hc.card_inj hadm hbA hbA' (by rw [herase, herase', Finset.card_erase_of_mem hbA,
    Finset.card_erase_of_mem hbA'])
  rw [hb] at hb'
  obtain ⟨rfl, -⟩ := Event.own.inj hb'
  exact (glob_shape hd hG hB hrun).eq_of hx.upTo hw hw' fun h h' => h.2.1.trans h'.2.1.symm

variable (h0 : Words allocs pin G)
include h0

/-- **Every access's bytes**: a parameter's, read; the input's word of its CTA, read; the partial's word of its CTA,
by thread 0's store at record 12; the counter's, by an atom at record 14; a partial's word, read by the last arriver
after its acquire fence; or `out`'s, by the last arriver's store at record `24 + 8G`. -/
theorem region {e : E} {l : Loc} (hm : X.IsMemOp e) (hi : ¬X.IsInit e) (hl : X.In e l) :
    ((l ∈ p0 ∨ l ∈ p1 ∨ l ∈ p2 ∨ l ∈ p3) ∧ ¬X.Writes e) ∨
    (¬X.Writes e ∧ ∃ c < G, Byte (launch G B D pin ppart pctr pout allocs) (pin + 4 * c) l) ∨
    (∃ t ls m, (t.2 : Nat) = 0 ∧ X.ev e = .own t (t, 12) 0 (.acc ⟨ls, .write .weak (m % 2 ^ (8 * 4))⟩) ∧
      Byte (launch G B D pin ppart pctr pout allocs) (ppart + 4 * t.1) l) ∨
    (∃ t x, X.ev e = .own t (t, 14) 0 x ∧ X.Writes e ∧ l ∈ L ∧ Byte (launch G B D pin ppart pctr pout allocs) pctr l) ∨
    (∃ t i ls v j, X.ev e = .own t (t, i) 0 (.acc ⟨ls, .read .weak .ret v⟩) ∧ 15 < i ∧ Last (runs t) G ∧ j < G ∧
      ((launch G B D pin ppart pctr pout allocs).env d t.1 t.2).bytes (.sp .global) 4 4 (addr ppart j) = some ls ∧
      Byte (launch G B D pin ppart pctr pout allocs) (ppart + 4 * j) l) ∨
    (∃ t lo f, X.ev e = .own t (t, 24 + 8 * G) 0 (.acc ⟨lo, .write .weak (f % 2 ^ (8 * 4))⟩) ∧ Last (runs t) G ∧
      Byte (launch G B D pin ppart pctr pout allocs) pout l) := by
  have hD := KDecoded.is_of decoded hd
  have hpp := ptr_lt hd hℓ
  rcases ev_shape hd hG hB hrun hx hadm hpp e with hi' | ⟨t, i, x, h, hr, hs⟩
  · exact absurd hi' hi
  have hc := cta_lt t
  have hlx : l ∈ x.fp := by simpa [Exec.In, Exec.fp, h] using hl
  have hG32 : G % 2 ^ 32 = G := Nat.mod_eq_of_lt (by omega)
  rcases hs with hs | ⟨-, v, hs⟩ | ⟨-, v, hs⟩ | ⟨-, v, hs⟩ | ⟨-, v, hs⟩ | ⟨h0', ⟨rfl, ls, v, hs, hb⟩ |
    ⟨rfl, ls, m, hs, hb⟩ | ⟨rfl, hs⟩ | ⟨rfl, -, -, la, u, hs, hb⟩ | ⟨rfl, hs⟩ |
    ⟨hlt, hlast, ⟨j, ls, y, hs, hb, hj⟩ | ⟨rfl, lo, f, hs, hb⟩⟩⟩
  all_goals simp only [ex, ldx, stw, fa, fq, atm, StepOut.mk.injEq, List.cons.injEq, and_true] at hs
  all_goals subst hs
  · simp [Exec.IsMemOp, Exec.Reads, Exec.Writes, Exec.acc?, h] at hm
  all_goals try (simp [Exec.IsMemOp, Exec.Reads, Exec.Writes, Exec.acc?, h] at hm; done)
  · simp only [Ev.fp] at hlx
    exact .inl ⟨.inl hlx, by simp [Exec.Writes, Exec.acc?, h, Op.writes]⟩
  · simp only [Ev.fp] at hlx
    exact .inl ⟨.inr (.inl hlx), by simp [Exec.Writes, Exec.acc?, h, Op.writes]⟩
  · simp only [Ev.fp] at hlx
    exact .inl ⟨.inr (.inr (.inl hlx)), by simp [Exec.Writes, Exec.acc?, h, Op.writes]⟩
  · simp only [Ev.fp] at hlx
    exact .inl ⟨.inr (.inr (.inr hlx)), by simp [Exec.Writes, Exec.acc?, h, Op.writes]⟩
  · rw [addr_words hℓ h0 hc (by omega)] at hb
    exact .inr (.inl ⟨by simp [Exec.Writes, Exec.acc?, h, Op.writes], t.1, hc, bytes_loc hD _ hb hlx⟩)
  · rw [addr_words hℓ h1 hc (by omega)] at hb
    exact .inr (.inr (.inl ⟨t, ls, m, h0', h, bytes_loc hD _ hb hlx⟩))
  · rw [Nat.mod_eq_of_lt hpp.2.2.1] at hb
    obtain rfl := ctr_bytes hd hG hB hrun hx hadm hℓ hL t hb
    exact .inr (.inr (.inr (.inl ⟨t, _, h, by simp [Exec.Writes, Exec.acc?, h, Op.writes], hlx, bytes_loc hD _ hL hlx⟩)))
  · rw [hG32] at hj
    have hb' := hb
    rw [addr_words hℓ h1 hj (by omega)] at hb'
    exact .inr (.inr (.inr (.inr (.inl ⟨t, i, ls, y, j, h, hlt, hlast, hj, hb, bytes_loc hD _ hb' hlx⟩))))
  · rw [Nat.mod_eq_of_lt hpp.2.2.2] at hb
    rw [hG32] at h
    exact .inr (.inr (.inr (.inr (.inr ⟨t, lo, f, h, hlast, bytes_loc hD _ hb hlx⟩))))

/-- **No race**: two overlapping accesses one of which writes are the counter's atoms, atomic with each other
(`CountedFp`), or a CTA's partial store and the last arriver's load of it, caused (`partial_cause`); every other two lie
apart (`Apart`) or are one event (`EvShape.acc_unique`; two `out` stores are of the one last arriver, `card_inj`). -/
theorem no_race : ¬X.Race := by
  classical
  obtain ⟨A, hA, -⟩ := atoms hd hG hB hrun hx hadm hℓ
  have hc := counted hd hG hB hrun hx hadm hℓ hdis h1 hL hA
  have hdis' := hdis
  simp only [Apart, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    List.Pairwise.nil, and_true] at hdis'
  have key : ∀ {w o l}, w ≠ o → X.IsMemOp w → X.IsMemOp o → ¬X.IsInit w → ¬X.IsInit o → X.In w l → X.In o l → X.Writes w →
      X.AtomicWith w o ∨ X.Cause w o ∨ X.Cause o w := by
    intro w o l hne hmw hmo hiw hio hlw hlo hw
    rcases region hd hG hB hrun hx hadm hℓ hdis h1 hL hz h0 hmw hiw hlw with ⟨-, hnw⟩ | ⟨hnw, -⟩ |
      ⟨t, ls, m, ht0, hwe, hbw⟩ | ⟨t, x, hwe, -, hlL, hbw⟩ | ⟨t, i, ls, v, j, hwe, -, -, -, -, -⟩ |
      ⟨t, _, _, hwe, hlast, hbw⟩
    · exact absurd hw hnw
    · exact absurd hw hnw
    · rcases region hd hG hB hrun hx hadm hℓ hdis h1 hL hz h0 hmo hio hlo with ⟨hlp, -⟩ |
        ⟨-, c, hc', hbo⟩ | ⟨t', ls', m', ht0', hoe, hbo⟩ | ⟨_, _, _, -, -, hbo⟩ |
        ⟨t', i', ls', v', j', hoe, hi', hlast', hj', -, hbo⟩ | ⟨_, _, _, -, -, hbo⟩
      · exact (param_byte hlp hbw).elim
      · obtain ⟨q, hq, q', hq', he⟩ := byte_meet hbw hbo
        have := cta_lt t
        omega
      · obtain ⟨q, hq, q', hq', he⟩ := byte_meet hbw hbo
        have e1 : (t.1 : Nat) = t'.1 := by omega
        obtain rfl : t = t' := Prod.ext (Fin.ext e1) (Fin.ext (ht0.trans ht0'.symm))
        exact absurd ((glob_shape hd hG hB hrun).acc_unique hx.upTo hwe hoe) hne
      · obtain ⟨q, hq, q', hq', he⟩ := byte_meet hbw hbo
        have := cta_lt t
        omega
      · obtain ⟨q, hq, q', hq', he⟩ := byte_meet hbw hbo
        have e1 : (t.1 : Nat) = j' := by omega
        obtain ⟨st, tj, _, _, htj, htj0, hst, -, hcs⟩ :=
          partial_cause hd hG hB hrun hx hadm hℓ hdis h1 hL hz hoe (by simp [Exec.tcgen05, hoe]) hi' hlast' hj'
        obtain rfl : tj = t := Prod.ext (Fin.ext (htj.trans e1.symm)) (Fin.ext (htj0.trans ht0.symm))
        obtain rfl := (glob_shape hd hG hB hrun).acc_unique hx.upTo hst hwe
        exact .inr (.inl hcs)
      · obtain ⟨q, hq, q', hq', he⟩ := byte_meet hbw hbo
        have := cta_lt t
        omega
    · rcases region hd hG hB hrun hx hadm hℓ hdis h1 hL hz h0 hmo hio hlo with ⟨hlp, -⟩ |
        ⟨-, c, hc', hbo⟩ | ⟨t', -, -, -, -, hbo⟩ | ⟨t', x', hoe, how, -, -⟩ |
        ⟨-, -, -, -, j', -, -, -, hj', -, hbo⟩ | ⟨_, _, _, -, -, hbo⟩
      · exact (param_byte hlp hbw).elim
      · obtain ⟨q, hq, q', hq', he⟩ := byte_meet hbw hbo
        omega
      · obtain ⟨q, hq, q', hq', he⟩ := byte_meet hbw hbo
        have := cta_lt t'
        omega
      · have hwA : w ∈ A := (hA w).2 ⟨t, x, hwe, hw⟩
        have hoA : o ∈ A := (hA o).2 ⟨t', x', hoe, how⟩
        exact .inl (hc.atomic w hwA o hoA)
      · obtain ⟨q, hq, q', hq', he⟩ := byte_meet hbw hbo
        omega
      · obtain ⟨q, hq, q', hq', he⟩ := byte_meet hbw hbo
        omega
    · simp [Exec.Writes, Exec.acc?, hwe, Op.writes] at hw
    · rcases region hd hG hB hrun hx hadm hℓ hdis h1 hL hz h0 hmo hio hlo with ⟨hlp, -⟩ |
        ⟨-, c, hc', hbo⟩ | ⟨t', -, -, -, -, hbo⟩ | ⟨_, _, _, -, -, hbo⟩ |
        ⟨-, -, -, -, j', -, -, -, hj', -, hbo⟩ | ⟨t', _, _, hoe, hlast', -⟩
      · exact (param_byte hlp hbw).elim
      · obtain ⟨q, hq, q', hq', he⟩ := byte_meet hbw hbo
        omega
      · obtain ⟨q, hq, q', hq', he⟩ := byte_meet hbw hbo
        have := cta_lt t'
        omega
      · obtain ⟨q, hq, q', hq', he⟩ := byte_meet hbw hbo
        omega
      · obtain ⟨q, hq, q', hq', he⟩ := byte_meet hbw hbo
        omega
      · exact absurd (out_one hd hG hB hrun hx hadm hℓ hdis h1 hL hz hwe hlast hoe hlast') hne
  rintro ⟨l, a, b, hw, hmb, hia, hib, hla, hlb, hu, hat, hca, hcb, -⟩
  rcases key (Exec.ne_of_conflict hia hu hat) (.inr hw) hmb hia hib hla hlb hw with h | h | h
  exacts [hat h, hca h, hcb h]

/-- **A non-initial write writes a number**: a store its register's, an atom its update of the count it read
(`atom_count`). -/
theorem wv_num {w : E} (hw : X.Writes w) (hi : ¬X.IsInit w) : ∃ n, X.wv w = .num n := by
  obtain ⟨A, hA, -⟩ := atoms hd hG hB hrun hx hadm hℓ
  rcases (glob_shape hd hG hB hrun).ev_cases hx.upTo (th_units hd hG hB hrun) w with ⟨l0, hi0⟩ | ⟨t, i, _, _, x, h, rfl, rfl, -, -⟩
  · exact absurd ⟨l0, _, hi0⟩ hi
  rcases ev_kind hd hG hB hrun hx hadm hℓ h with rfl | ⟨f, rfl⟩ | ⟨fp, ⟨v, rfl⟩ | ⟨n, rfl⟩ | ⟨v, rfl, hi17⟩⟩
  · simp [Exec.Writes, Exec.acc?, h] at hw
  · simp [Exec.Writes, Exec.acc?, h] at hw
  · simp [Exec.Writes, Exec.acc?, h, Op.writes] at hw
  · exact ⟨n, by simp [Exec.wv, h, Exec.acc?]⟩
  · simp only at hi17
    subst hi17
    obtain ⟨n, hn, -⟩ := atom_count hd hG hB hrun hx hadm hℓ hdis h1 hL hz hA w ((hA w).2 ⟨t, _, h, hw⟩)
    simp only [Exec.rv, h, Op.rv?, Option.getD_some, Exec.acc?, Op.mapR, Option.bind_some, Option.bind_none, Option.getD_none] at hn
    subst hn
    exact ⟨(n % 2 ^ 32 + 1) % 2 ^ 32, by simp [Exec.wv, h, Upd.eval, AtomOp.apply, AluOp.apply, Exec.acc?]⟩

/-- An access's byte is a parameter's or an allocation's. -/
theorem loc_byte {e : E} {l : Loc} (hm : X.IsMemOp e) (hi : ¬X.IsInit e) (hl : X.In e l) : l.ByteAt none := by
  rcases region hd hG hB hrun hx hadm hℓ hdis h1 hL hz h0 hm hi hl with ⟨hlp, -⟩ | ⟨-, _, _, hb⟩ |
    ⟨_, _, _, -, -, hb⟩ | ⟨_, _, -, -, -, hb⟩ | ⟨_, _, _, _, _, -, -, -, -, -, hb⟩ | ⟨_, _, _, -, -, hb⟩
  · rcases hlp with hl | hl | hl | hl <;> simp only [p0, p1, p2, p3, List.mem_map, List.mem_range] at hl <;>
      obtain ⟨j, -, rfl⟩ := hl <;> rfl
  all_goals obtain ⟨a, o, rfl⟩ := byte_alloc hb
  all_goals rfl

/-- **Every read returns a number**: its sources write numbers (`wv_num`) or are initial values of a parameter's or an
allocation's bytes, never an object's state (`KLaunch.init_byte_obj`, `rv_num`). -/
theorem read_num {r : E} (hr : X.Reads r) (hi : ¬X.IsInit r) : ∃ n, X.rv r = .num n := by
  refine rv_num hadm hr fun w l hrf => ?_
  obtain ⟨hw, -, hwl, hrl⟩ := hadm.wf.rf_wf w l r hrf
  by_cases hwi : X.IsInit w
  · obtain ⟨l', v, hv⟩ := hwi
    have : l = l' := by simpa [Exec.In, Exec.fp, hv] using hwl
    subst this
    have hbyte := loc_byte hd hG hB hrun hx hadm hℓ hdis h1 hL hz h0 (.inl hr) hi hrl
    rw [Exec.wv, hv, hx.initial_value hv]
    exact KLaunch.init_byte_obj _ _ hbyte
  · obtain ⟨n, hn⟩ := wv_num hd hG hB hrun hx hadm hℓ hdis h1 hL hz h0 hw hwi
    rw [hn]; rfl

/-- **A partial's load by the last arriver reads its CTA's store**: each byte's source is the store, no initial value
(`partial_cause`, `Admitted.no_read_init`) and no other write of the word (`region`), so it returns what the store wrote
(`Admitted.rv_eq`). -/
theorem load_reads {ld : E} {t : Th G B D pin ppart pctr pout allocs} {i : Nat} {ls : List Loc} {v : Val}
    (hld : X.ev ld = .own t (t, i) 0 (.acc ⟨ls, .read .weak .ret v⟩)) (hi : 15 < i) (hlast : Last (runs t) G)
    {j : Nat} (hj : j < G)
    (hb : ((launch G B D pin ppart pctr pout allocs).env d t.1 t.2).bytes (.sp .global) 4 4 (addr ppart j) = some ls) :
    ∃ sj tj m, (tj.1 : Nat) = j ∧ (tj.2 : Nat) = 0 ∧
      X.ev sj = .own tj (tj, 12) 0 (.acc ⟨ls, .write .weak (m % 2 ^ (8 * 4))⟩) ∧ X.rv ld = X.wv sj := by
  have hD := KDecoded.is_of decoded hd
  have hdis' := hdis
  simp only [Apart, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    List.Pairwise.nil, and_true] at hdis'
  obtain ⟨st, tj, ls', m, htj, htj0, hst, hb', hcs⟩ :=
    partial_cause hd hG hB hrun hx hadm hℓ hdis h1 hL hz hld (by simp [Exec.tcgen05, hld]) hi hlast hj
  rw [bytes_global hD _ tj.1 tj.2 t.1 t.2, hb] at hb'
  obtain rfl := Option.some.inj hb'
  have hrd : X.Reads ld := by simp [Exec.Reads, Exec.acc?, hld, Op.reads]
  have hbj : ∀ l ∈ ls, Byte (launch G B D pin ppart pctr pout allocs) (ppart + 4 * j) l := fun l hl => by
    rw [← addr_words hℓ h1 hj (by omega)]; exact bytes_loc hD _ hb hl
  refine ⟨st, tj, m, htj, htj0, hst, hadm.rv_eq hrd (fun l hl => ?_)
    (by simp [Exec.fp, hst, hld, Ev.fp]) (.inr ⟨m % 2 ^ 32, 8, by simp [Exec.wv, hst, Exec.acc?], fun l hl => by
      obtain ⟨q, -, hq⟩ := hbj l (by simpa [Exec.fp, hld, Ev.fp] using hl)
      obtain ⟨k, Al, -, -, -, rfl⟩ := allocLoc_byte hq
      rw [hx.space]; rfl,
      by simpa [Exec.fp, hld, Ev.fp, bytes_length hb] using Nat.mod_lt m (by decide : 0 < 2 ^ 32)⟩)⟩
  have hl' : l ∈ ls := by simpa [Exec.In, Exec.fp, hld, Ev.fp] using hl
  obtain ⟨w, hrf⟩ := hadm.wf.rf_total ld l hrd hl
  obtain ⟨hw, -, hwl, -⟩ := hadm.wf.rf_wf w l ld hrf
  by_cases hwi : X.IsInit w
  · exact (hadm.no_read_init hrf (not_nc_acc hld) hwi (x := st)
      (by simp [Exec.Writes, Exec.acc?, hst, Op.writes]) (by simpa [Exec.In, Exec.fp, hst, Ev.fp] using hl')
      (not_init_own hst) (fun e => by subst e; rw [hst] at hld; simp at hld) hcs).elim
  rcases region hd hG hB hrun hx hadm hℓ hdis h1 hL hz h0 (.inr hw) hwi hwl with ⟨-, hnw⟩ | ⟨hnw, -⟩ |
    ⟨t', _, _, ht0', hwe, hbw⟩ | ⟨_, _, -, -, -, hbw⟩ | ⟨_, _, _, _, _, hwe, -, -, -, -, -⟩ | ⟨_, _, _, -, -, hbw⟩
  · exact absurd hw hnw
  · exact absurd hw hnw
  · obtain ⟨q, hq, q', hq', he⟩ := byte_meet hbw (hbj l hl')
    have e1 : (t'.1 : Nat) = tj.1 := by have := cta_lt t'; omega
    obtain rfl : t' = tj := Prod.ext (Fin.ext e1) (Fin.ext (ht0'.trans htj0.symm))
    obtain rfl := (glob_shape hd hG hB hrun).acc_unique hx.upTo hwe hst
    exact hrf
  · obtain ⟨q, hq, q', hq', he⟩ := byte_meet hbw (hbj l hl'); omega
  · simp [Exec.Writes, Exec.acc?, hwe, Op.writes] at hw
  · obtain ⟨q, hq, q', hq', he⟩ := byte_meet hbw (hbj l hl'); omega

/-- **No read of leftover contents**: a parameter's bytes start as its argument's (`init_p0`), the input's as the host
wrote them (`Filled`), the counter's as zero (`Zero`); a partial's load reads no initial value, its CTA's store being
caused before it (`partial_cause`, `Admitted.no_read_init`); every other write writes a number (`wv_num`). -/
theorem no_leftover (hin : Filled (launch G B D pin ppart pctr pout allocs) d pin G) (i : E) : ¬X.ReadsLeftover i := by
  have hD := KDecoded.is_of decoded hd
  rintro ⟨-, w, l, hrf, hwv⟩
  obtain ⟨hw, hr, hwl, hil⟩ := hadm.wf.rf_wf w l i hrf
  have hi := hr.not_init
  by_cases hwi : X.IsInit w
  swap
  · obtain ⟨n, hn⟩ := wv_num hd hG hB hrun hx hadm hℓ hdis h1 hL hz h0 hw hwi
    rw [hn] at hwv; cases hwv
  obtain ⟨l', v, hv⟩ := id hwi
  have : l = l' := by simpa [Exec.In, Exec.fp, hv] using hwl
  subst this
  have hinit : (launch G B D pin ppart pctr pout allocs).init d l = .leftover := by
    have := hwv
    rw [Exec.wv, hv, hx.initial_value hv] at this
    exact this
  rcases region hd hG hB hrun hx hadm hℓ hdis h1 hL hz h0 (.inl hr) hi hil with ⟨hlp, -⟩ | ⟨-, c, hc, q, hq, hql⟩ |
    ⟨t, ls, m, -, he, -⟩ | ⟨_, _, -, -, -, q, hq, hql⟩ | ⟨t, i', ls, v', j, he, hi', hlast, hj, hb, -⟩ |
    ⟨t, lo, f, he, -, -⟩
  · rcases hlp with hl | hl | hl | hl <;> obtain ⟨n, hn⟩ := List.mem_iff_getElem?.1 hl
    · rw [init_p0 hd n l hn] at hinit; cases hinit
    · rw [init_p1 hd n l hn] at hinit; cases hinit
    · rw [init_p2 hd n l hn] at hinit; cases hinit
    · rw [init_p3 hd n l hn] at hinit; cases hinit
  · exact hin (4 * c + q) (by omega) l (by rw [← Nat.add_assoc]; exact hql) hinit
  · simp [Exec.Reads, Exec.acc?, he, Op.reads] at hr
  · rw [hz q hq l hql] at hinit; cases hinit
  · obtain ⟨st, tj, ls', m, -, -, hst, hb', hcs⟩ := partial_cause hd hG hB hrun hx hadm hℓ hdis h1 hL hz he (by simp [Exec.tcgen05, he]) hi' hlast hj
    rw [bytes_global hD _ tj.1 tj.2 t.1 t.2, hb] at hb'
    obtain rfl := Option.some.inj hb'
    exact hadm.no_read_init hrf (not_nc_acc he) hwi (x := st) (by simp [Exec.Writes, Exec.acc?, hst, Op.writes])
      (by simpa [Exec.In, Exec.fp, hst, he, Ev.fp] using hil) (not_init_own hst)
      (fun e => by subst e; rw [hst] at he; simp at he) hcs
  · simp [Exec.Reads, Exec.acc?, he, Op.reads] at hr

/-- **No access outside a CTA's lifetime**: no byte is shared. -/
theorem no_lifetime (hc : ∀ y l, ¬X.CancelIn y l) : ¬X.OutsideLifetime := by
  have hx' := hx
  obtain ⟨-, -, -, -, -, -, -, hsp, -⟩ := hx'
  rintro ⟨y, l, hr, -⟩
  have remote := hr.resolve_right (hc y l)
  have hi := remote.not_init
  obtain ⟨hm, hl, hsh, -⟩ := remote
  have hbyte := loc_byte hd hG hB hrun hx hadm hℓ hdis h1 hL hz h0 hm hi hl
  rw [hsp] at hsh
  rcases d.V.spaceOf_gridByte hbyte with h | h <;> simp [KLaunch.prog, h] at hsh

/-- **Every access within its definition**: each read returns a number (`read_num`), on which the atom's update is
defined; no unit, no `ld.global.nc`; no write writes an object's state (`wv_num`, `KLaunch.init_byte_obj`); no byte is local. -/
theorem valid : ¬X.Invalid := by
  have hx' := hx
  obtain ⟨-, -, -, -, -, -, -, hsp, -⟩ := hx'
  rintro (⟨e, a, ha, hdef⟩ | ⟨w, w', hco, -, hobj, -⟩ | ⟨e, l, hst, hin, hloc⟩)
  · rcases (glob_shape hd hG hB hrun).ev_cases hx.upTo (th_units hd hG hB hrun) e with ⟨l, h⟩ | ⟨t, i, _, _, x, h, rfl, rfl, -, -⟩
    · simp [Exec.acc?, h] at ha
    rcases ev_kind hd hG hB hrun hx hadm hℓ h with rfl | ⟨f, rfl⟩ | ⟨fp, ⟨v, rfl⟩ | ⟨n, rfl⟩ | ⟨v, rfl, -⟩⟩
    all_goals simp [Exec.acc?, h] at ha
    all_goals subst ha
    · obtain ⟨n, hn⟩ := read_num hd hG hB hrun hx hadm hℓ hdis h1 hL hz h0
        (by simp [Exec.Reads, Exec.acc?, h, Op.reads]) (not_init_own h)
      simp [Exec.rv, h, Op.rv?, Exec.acc?] at hn; subst hn; simp [Op.defined, Val.obj] at hdef
    · simp [Op.defined] at hdef
    · obtain ⟨n, hn⟩ := read_num hd hG hB hrun hx hadm hℓ hdis h1 hL hz h0
        (by simp [Exec.Reads, Exec.acc?, h, Op.reads]) (not_init_own h)
      simp [Exec.rv, h, Op.rv?, Exec.acc?] at hn; subst hn; simp [Op.defined, Upd.eval] at hdef
  · obtain ⟨hw, hw', l, hwl, hwl'⟩ := hadm.wf.co_wf w w' hco
    by_cases hwi : X.IsInit w
    · obtain ⟨l', v, hv⟩ := hwi
      have : l = l' := by simpa [Exec.In, Exec.fp, hv] using hwl
      subst this
      by_cases hwi' : X.IsInit w'
      · exact hadm.co_cycle hco (hadm.wf.co_init w' w hwi' hw ⟨l, hwl', hwl⟩
          (fun e => by subst e; exact hadm.wf.co_irrefl _ hco))
      · have hbyte := loc_byte hd hG hB hrun hx hadm hℓ hdis h1 hL hz h0 (.inr hw') hwi' hwl'
        have : (X.wv w).obj = false := by rw [Exec.wv, hv, hx.initial_value hv]; exact KLaunch.init_byte_obj _ _ hbyte
        rw [this] at hobj; cases hobj
    · obtain ⟨n, hn⟩ := wv_num hd hG hB hrun hx hadm hℓ hdis h1 hL hz h0 hw hwi
      rw [hn] at hobj; cases hobj
  · by_cases hi : X.IsInit e
    · obtain ⟨l', v, h⟩ := hi; simp [Exec.strong, Exec.scope?, h, Exec.acc?] at hst
    have hbyte := loc_byte hd hG hB hrun hx hadm hℓ hdis h1 hL hz h0
      (in_mem hd hG hB hrun hx hadm hℓ hin hi) hi hin
    rw [hsp] at hloc
    rcases d.V.spaceOf_gridByte hbyte with h | h <;> simp [KLaunch.prog, h] at hloc

/-- **No Tensor Memory held**: an initial allocator state is all free (`KLaunch.init_owed`); every other write writes a
number (`wv_num`). -/
theorem no_leak : ¬X.Leak := by
  rintro ⟨w, hwv, -⟩
  have hw := Exec.writes_of_owed hwv
  by_cases hwi : X.IsInit w
  · obtain ⟨l, v, h⟩ := hwi
    simp only [Exec.wv, h, Exec.acc?, Op.mapR] at hwv
    rw [hx.initial_value h] at hwv
    exact Bool.false_ne_true ((KLaunch.init_owed _ _ _).symm.trans hwv)
  · obtain ⟨n, hn⟩ := wv_num hd hG hB hrun hx hadm hℓ hdis h1 hL hz h0 hw hwi
    rw [hn] at hwv; cases hwv

/-- **No fault** in an admitted execution of runs stopped anywhere. -/
theorem fault_free (hin : Filled (launch G B D pin ppart pctr pout allocs) d pin G) : ¬X.Faulty :=
  Exec.not_faulty (no_race hd hG hB hrun hx hadm hℓ hdis h1 hL hz h0)
    (no_leftover hd hG hB hrun hx hadm hℓ hdis h1 hL hz h0 hin) (no_window hd hG hB hrun hx hadm hℓ)
    (valid hd hG hB hrun hx hadm hℓ hdis h1 hL hz h0)
    (by rintro ⟨_, _, ⟨_, _, _, _, _, h⟩, -⟩; exact no_nc hd hG hB hrun hx hadm hℓ h)
    (hx.noRetryCancel ((KDecoded.is_of decoded hd).noCancel (by simp [body])) hrun)
    (no_lifetime hd hG hB hrun hx hadm hℓ hdis h1 hL hz h0
      (hx.noCancelIn ((KDecoded.is_of decoded hd).noCancel (by simp [body])) hrun)) (no_leak hd hG hB hrun hx hadm hℓ hdis h1 hL hz h0)

end Facts

/-- **The program does not hang**, for every launch `th_annot` covers: no record of the kernel waits (`ann_calm`), so no
event blocks, while a stall leaves a thread at an event that does (`not_hang`). -/
theorem not_hangs {d : KDecoded} (hd : decodeKernelText text = .ok d) {G B D pin ppart pctr pout : Nat}
    {allocs : List Alloc} (hG : G < 2 ^ 31) (hB : B ≤ 1024) :
    ¬((launch G B D pin ppart pctr pout allocs).prog d).Hangs := by
  rintro ⟨runs, -, E, X, DN, _, hx, hh, hth⟩
  have hrun : ∀ th, ∃ s, Run (((launch G B D pin ppart pctr pout allocs).prog d).env th)
      (((launch G B D pin ppart pctr pout allocs).prog d).env th).start (runs th) s :=
    fun th => let ⟨s, g, _⟩ := hth th; ⟨s, g⟩
  refine not_hang (fun e => ?_) hh.whole
  rcases (glob_shape hd hG hB hrun).ev_cases hx.upTo (th_units hd hG hB hrun) e with ⟨l, h⟩ | ⟨t, i, _, _, x, h, rfl, rfl, hr, -⟩
  · simp [Exec.blocks, h, Exec.acc?]
  obtain ⟨s, g⟩ := hrun t
  cases x with
  | acc a =>
    obtain ⟨fp, a⟩ := a
    simpa [Exec.blocks, h, Exec.acc?] using ann_calm ((th_annot hd hG hB t).run g) _ (List.mem_of_getElem? hr) _ fp a rfl rfl
  | _ => simp [Exec.blocks, h, Exec.acc?]

/-! ## The theorems -/

/-- The counter's bytes, where its pointer names an aligned word of an allocation. -/
theorem ctr_L {d : KDecoded} (hd : decodeKernelText text = .ok d) {G B D pin ppart pctr pout : Nat} {allocs : List Alloc}
    (hℓ : (launch G B D pin ppart pctr pout allocs).Admits d) (h2 : Words allocs pctr 1) :
    ∃ L, ((launch G B D pin ppart pctr pout allocs).env d 0 0).bytes (.sp .global) 4 4 pctr = some L := by
  obtain ⟨a, o, A, hA, hp, ho, hal⟩ := h2
  have := bytes_1 hd hℓ hA hp (by omega) hal 0 0
  rw [Nat.mod_eq_of_lt (ptr_lt hd hℓ).2.2.1] at this
  exact ⟨_, this⟩

/-- **What the counter outputs** in an execution `X` of runs `runs` of the launch: the last arriver's (`Last`: its atom
read `G − 1`) store of `out`'s word at record `24 + 8G` is the one write of its bytes beside their initial values,
coherence-last, and stores `f`, a left fold of `add.rn.f32` from `+0` over the `G` partials in index order (`Folds`),
where partial `j` is what CTA `j`'s thread 0 stored at record 12, the number its load of input word `j` at record 10
read. -/
def Output (d : KDecoded) (G B D pin ppart pctr pout : Nat) (allocs : List Alloc)
    (runs : Th G B D pin ppart pctr pout allocs → List (StepOut Loc)) {E : Type}
    (X : Exec (ids (Th G B D pin ppart pctr pout allocs) Nat Nat Loc) E) : Prop :=
  ∃ st t lo f, X.ev st = .own t (t, 24 + 8 * G) 0 (.acc ⟨lo, .write .weak (f % 2 ^ (8 * 4))⟩) ∧ Last (runs t) G ∧
    ((launch G B D pin ppart pctr pout allocs).env d t.1 t.2).bytes (.sp .global) 4 4 pout = some lo ∧
    (∀ w, X.Writes w → ¬X.IsInit w → X.Overlap w st → w = st) ∧
    (∀ w, X.Writes w → X.Overlap w st → w ≠ st → X.co w st) ∧
    ∃ xs : List It, xs.length = G ∧ Folds xs f ∧
      ∀ j it, xs[j]? = some it → ∃ sj tj m, (tj.1 : Nat) = j ∧ (tj.2 : Nat) = 0 ∧
        X.ev sj = .own tj (tj, 12) 0 (.acc ⟨it.inp, .write .weak m⟩) ∧
        ((launch G B D pin ppart pctr pout allocs).env d tj.1 tj.2).bytes (.sp .global) 4 4 (ppart + 4 * j) =
          some it.inp ∧ it.x = X.wv sj ∧
        ∃ ld ls x n, X.ev ld = .own tj (tj, 10) 0 (.acc ⟨ls, .read .weak .ret x⟩) ∧
          ((launch G B D pin ppart pctr pout allocs).env d tj.1 tj.2).bytes (.sp .global) 4 4 (pin + 4 * j) = some ls ∧
          Loaded 4 x n ∧ m = n % 2 ^ (8 * 4)

section Thm

variable {d : KDecoded} (hd : decodeKernelText text = .ok d) {G B D pin ppart pctr pout : Nat} {allocs : List Alloc}
  (hℓ : (launch G B D pin ppart pctr pout allocs).Admits d) (h0 : Words allocs pin G) (h1 : Words allocs ppart G)
  (h2 : Words allocs pctr 1) (hdis : Apart G pin ppart pctr pout)
  (hz : Zero (launch G B D pin ppart pctr pout allocs) d pctr)
include hd hℓ h0 h1 h2 hdis hz

/-- **No fault**, for every launch the contract admits (one-dimensional, `KLaunch.line`: `G` CTAs of `B` threads)
whose input and partials pointers each name `G` aligned words of an allocation and whose counter pointer names one
(`Words`), the input's, partials', counter's and output's words apart (`Apart`), the input written (`Filled`) and the
counter zero (`Zero`): no admitted execution of runs stopped anywhere (each thread's run from its start) is faulty
(`fault_free`: no race, `no_race`; no read of leftover contents, `no_leftover`; nothing invalid, `valid`; no shared
byte, no mbarrier, no `ld.global.nc`, no Tensor Memory). -/
theorem no_fault (hin : Filled (launch G B D pin ppart pctr pout allocs) d pin G)
    {runs : Th G B D pin ppart pctr pout allocs → List (StepOut Loc)}
    (hrun : ∀ th, ∃ s, Run (((launch G B D pin ppart pctr pout allocs).prog d).env th)
      (((launch G B D pin ppart pctr pout allocs).prog d).env th).start (runs th) s)
    {E : Type} {X : Exec (ids (Th G B D pin ppart pctr pout allocs) Nat Nat Loc) E}
    (hx : ((launch G B D pin ppart pctr pout allocs).prog d).Executes runs X) (hadm : X.Admitted) : ¬X.Faulty := by
  obtain ⟨-, hG, -, hB⟩ := KLaunch.line_shape hℓ
  obtain ⟨L, hL⟩ := ctr_L hd hℓ h2
  exact fault_free hd hG hB hrun hx hadm hℓ hdis h1 hL hz h0 hin

/-- **The counter is safe** (`Prog.Safe`), for `no_fault`'s launches whose output pointer names a word (`Words`): it
is defined (`defined`), no thread's run is longer than `29 + 8·2^32` records (`ends`), nothing done is faulty
(`no_fault`), and it does not hang (`not_hangs`). -/
theorem safe (hin : Filled (launch G B D pin ppart pctr pout allocs) d pin G) (h3 : Words allocs pout 1) :
    ((launch G B D pin ppart pctr pout allocs).prog d).Safe := by
  obtain ⟨-, hG, -, hB⟩ := KLaunch.line_shape hℓ
  exact ⟨defined hd hG hB hℓ h0 h1 h2 h3,
    ⟨29 + 8 * 2 ^ 32, fun _ ⟨hrun, _⟩ _ _ hx hadm => ⟨fun th => let ⟨_, g⟩ := hrun th; ends hd hG hB th g,
      fun h => no_fault hd hℓ h0 h1 h2 hdis hz hin hrun hx hadm (.inl h),
      fun _ => no_fault hd hℓ h0 h1 h2 hdis hz hin hrun hx hadm⟩⟩,
    not_hangs hd hG hB⟩

/-- **The output**, for `no_fault`'s launches, `Filled` aside: every admitted execution of complete runs outputs
`Output`: partial `j` is the store `load_reads` finds, its number the one `partial_load` reads, the one the launch gives
that word (`input_read`). A last arriver exists (`CountedFp.card_surj`: every CTA's thread 0 adds, so there are `G`
atoms, and one reads `G − 1`). -/
theorem output {runs : Th G B D pin ppart pctr pout allocs → List (StepOut Loc)}
    (hc : ((launch G B D pin ppart pctr pout allocs).prog d).Complete runs)
    {E : Type} {X : Exec (ids (Th G B D pin ppart pctr pout allocs) Nat Nat Loc) E}
    (hx : ((launch G B D pin ppart pctr pout allocs).prog d).Executes runs X) (hadm : X.Admitted) :
    Output d G B D pin ppart pctr pout allocs runs X := by
  unfold Output
  classical
  obtain ⟨hG0, hG, hB0, hB⟩ := KLaunch.line_shape hℓ
  obtain ⟨L, hL⟩ := ctr_L hd hℓ h2
  have hrun : ∀ th, ∃ s, Run (((launch G B D pin ppart pctr pout allocs).prog d).env th)
      (((launch G B D pin ppart pctr pout allocs).prog d).env th).start (runs th) s :=
    fun th => let ⟨s, g, _⟩ := hc th; ⟨s, g⟩
  have hD := KDecoded.is_of decoded hd
  have hpp := ptr_lt hd hℓ
  have hdis' := hdis
  simp only [Apart, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    List.Pairwise.nil, and_true] at hdis'
  have hend : ∀ t : Th G B D pin ppart pctr pout allocs, ∃ s,
      ann ((launch G B D pin ppart pctr pout allocs).env d t.1 t.2) t.1 t.2 G 33 s (runs t) :=
    fun t => let ⟨s, g, hxs⟩ := hc.run (hc.not_cancels ((KDecoded.is_of decoded hd).noCancel (by simp [body]))) t; ⟨s, th_end hd hG hB t g hxs⟩
  -- every CTA's thread 0 adds: `G` atoms
  let S : Finset (Th G B D pin ppart pctr pout allocs) := Finset.univ.filter fun t => (t.2 : Nat) = 0
  have hS : ∀ t ∈ S, ∃ a, ∃ x, X.ev a = .own t (t, 14) 0 x ∧ X.Writes a := by
    intro t ht
    have ht0 : (t.2 : Nat) = 0 := (Finset.mem_filter.1 ht).2
    obtain ⟨s, hA⟩ := hend t
    simp only [ann] at hA
    rcases hA with ⟨hne, -⟩ | ⟨-, w0, w1, w2, w3, n0, n1, n2, n3, ls, x, m, ls', la, u, k, -, -, -, -, hrs⟩ |
      ⟨-, w0, w1, w2, w3, n0, n1, n2, n3, ls, x, m, ls', la, u, k, f, xs, lo, -, -, -, -, -, -, -, -, -, hrs⟩
    · exact absurd ht0 hne
    all_goals obtain ⟨a, ha⟩ := hx.own_event (ownAt_of_mem (mem_positions (i := 14)
      (x := .acc ⟨la, .rmw (.strong (.relaxed, .relaxed) .gpu) (.atom (.alu (.add 32)) [1] 4) (some .ret) u⟩)
      (by rw [hrs]; rfl)))
    all_goals exact ⟨a, _, ha, by simp [Exec.Writes, Exec.acc?, ha, Op.writes]⟩
  have hB0' : 0 < (launch G B D pin ppart pctr pout allocs).nthreads := by
    simp [KLaunch.nthreads, KLaunch.line]; omega
  have hSc : G ≤ S.card := by
    have := Finset.card_le_card_of_injOn (s := (Finset.univ : Finset (Fin (launch G B D pin ppart pctr pout allocs).nctas)))
      (t := S) (fun c => (c, ⟨0, hB0'⟩)) (by intro c _; simp [S]) (by intro c _ c' _ h; exact (Prod.mk.inj h).1)
    rw [Finset.card_fin] at this
    simpa [KLaunch.nctas, KLaunch.line] using this
  obtain ⟨A', hA', hA'c⟩ := atoms hd hG hB hrun hx hadm hℓ
  obtain ⟨t0, -⟩ := Finset.card_pos.1 (show 0 < S.card by omega)
  have hSA : S.card ≤ A'.card := Finset.card_le_card_of_surjOn
    (fun a => match X.ev a with | .own t _ _ _ => t | _ => t0) (by
      intro t ht
      obtain ⟨a, x, ha, haw⟩ := hS t ht
      exact ⟨a, (hA' a).2 ⟨t, x, ha, haw⟩, by simp only [ha]⟩)
  have hAc : A'.card = G := by omega
  have hcnt := counted hd hG hB hrun hx hadm hℓ hdis h1 hL hA'
  -- the last arriver: the atom reading `G − 1`
  obtain ⟨b, hbA, hbc⟩ := hcnt.card_surj hadm (k := G - 1) (by omega)
  obtain ⟨n, hn, hmod⟩ := atom_count hd hG hB hrun hx hadm hℓ hdis h1 hL hz hA' b hbA
  obtain ⟨tb, xb, hb, hbw⟩ := (hA' b).1 hbA
  obtain ⟨htb0, -, -, la, u, h17, hs17, -⟩ := atom_of hd hG hB hrun hx hadm hℓ hb hbw
  have hu : u = .num n := by
    simp only [atm, StepOut.mk.injEq, List.cons.injEq, and_true] at hs17
    subst hs17
    simpa [Exec.rv, hb, Op.rv?, Exec.acc?] using hn
  have hn' : n % 2 ^ 32 = G - 1 := by omega
  obtain ⟨s, hA36⟩ := hend tb
  simp only [ann] at hA36
  rcases hA36 with ⟨hne, -⟩ | ⟨-, w0, w1, w2, w3, n0, n1, n2, n3, ls, x, m, ls', la', u', k, hP, -, hk, hlk, hrs⟩ |
    ⟨-, w0, w1, w2, w3, n0, n1, n2, n3, ls, x, m, ls', la', u', k, f, xs, lo, hP, -, hk, hlk, hF, hIts, hxs, hge,
      hlo, hrs⟩
  · exact absurd htb0 hne
  · have h17' : (runs tb)[14]? = some (atm la' u') := by rw [hrs]; rfl
    rw [h17] at h17'
    simp only [Option.some.injEq, atm, StepOut.mk.injEq, List.cons.injEq, Ev.acc.injEq, Access.mk.injEq, Op.rmw.injEq, and_true] at h17'
    obtain ⟨-, -, -, -, rfl⟩ := h17'
    rw [hu] at hk
    simp only [Loaded] at hk
    exact (hlk (last_of (by omega) hG0 (by omega))).elim
  -- the last arriver's run: the loop over `G` partials, then the store
  obtain ⟨h0', h1', -, h3'⟩ := par_eq hd hG hB hx (Prog.runs_later hrun) hadm hpp (t := tb)
    (by rw [hrs]; exact List.prefix_append _ _) hP
  subst n0 n1 n3
  have hxl : xs.length = G := by have := ge_len hxs hge; omega
  have hlast : Last (runs tb) G := ⟨la', u', k, by rw [hrs]; rfl, by rw [hrs]; rfl, by rw [hrs]; rfl, hk, hlk⟩
  rw [Nat.mod_eq_of_lt hpp.2.2.2] at hlo
  obtain ⟨st, hst⟩ := hx.own_event (ownAt_of_mem (hrs ▸ out_pos (w0 := w0) (w1 := w1) (w2 := w2) (w3 := w3) (ls := ls)
    (x := x) (ls' := ls') (m := m) (la := la') (u := u') (xs := xs) (lo := lo) (f := f)))
  rw [hxl] at hst
  have hstw : X.Writes st := by simp [Exec.Writes, Exec.acc?, hst, Op.writes]
  have hone : ∀ w, X.Writes w → ¬X.IsInit w → X.Overlap w st → w = st := by
    rintro w hw hwi ⟨l, hwl, hstl⟩
    have hbo : Byte (launch G B D pin ppart pctr pout allocs) pout l :=
      bytes_loc hD _ hlo (by simpa [Exec.In, Exec.fp, hst, Ev.fp] using hstl)
    rcases region hd hG hB hrun hx hadm hℓ hdis h1 hL hz h0 (.inr hw) hwi hwl with ⟨-, hnw⟩ | ⟨hnw, -⟩ |
      ⟨t', _, _, -, -, hbw⟩ | ⟨_, _, -, -, -, hbw⟩ | ⟨_, _, _, _, _, hwe, -, -, -, -, -⟩ | ⟨t', _, _, hwe, hlast', -⟩
    · exact absurd hw hnw
    · exact absurd hw hnw
    · obtain ⟨q, hq, q', hq', he⟩ := byte_meet hbw hbo
      have := cta_lt t'
      omega
    · obtain ⟨q, hq, q', hq', he⟩ := byte_meet hbw hbo
      omega
    · simp [Exec.Writes, Exec.acc?, hwe, Op.writes] at hw
    · exact out_one hd hG hB hrun hx hadm hℓ hdis h1 hL hz hwe hlast' hst hlast
  refine ⟨st, tb, lo, f, hst, hlast, hlo, hone, fun w hw ho hne => ?_, xs, hxl, hF, fun j it hj => ?_⟩
  · by_cases hwi : X.IsInit w
    · exact hadm.wf.co_init w st hwi hstw ho hne
    · exact absurd (hone w hw hwi ho) hne
  · have hjG : j < G := hxl ▸ (List.getElem?_eq_some_iff.1 hj).1
    obtain ⟨ld, hld⟩ := hx.own_event (ownAt_of_mem (hrs ▸ load_pos (w0 := w0) (w1 := w1) (w2 := w2) (w3 := w3)
      (ls := ls) (x := x) (ls' := ls') (m := m) (la := la') (u := u') (lo := lo) (f := f) hj))
    have hbj := hIts j it hj
    obtain ⟨sj, tj, m', htj, htj0, hsj, hrv⟩ := load_reads hd hG hB hrun hx hadm hℓ hdis h1 hL hz h0 hld
      (by omega) hlast hjG hbj
    obtain ⟨ld', ls'', x', n', hld', hb', hx', hm'⟩ := partial_load hd hG hB hrun hx hadm hℓ h0 htj0 (hend tj) hsj
    refine ⟨sj, tj, _, htj, htj0, hsj, ?_, by simpa [Exec.rv, hld, Op.rv?, Exec.acc?] using hrv, ld', ls'', x', n', hld',
      htj ▸ hb', hx', hm'⟩
    rw [← addr_words hℓ h1 hjG (by omega), ← htj, bytes_global hD _ tj.1 tj.2 tb.1 tb.2, htj]
    exact hbj

open Classical in
/-- **The input's load returns the launch's number**: in an admitted execution of runs stopped anywhere, thread 0 of CTA
`c` (record 10) reads from input word `c` the number `v` whose bytes the word starts with. Every write of those bytes is
their initial value (`region`, `Apart`). -/
theorem input_read {runs : Th G B D pin ppart pctr pout allocs → List (StepOut Loc)}
    (hrun : ∀ th, ∃ s, Run (((launch G B D pin ppart pctr pout allocs).prog d).env th)
      (((launch G B D pin ppart pctr pout allocs).prog d).env th).start (runs th) s)
    {E : Type} {X : Exec (ids (Th G B D pin ppart pctr pout allocs) Nat Nat Loc) E}
    (hx : ((launch G B D pin ppart pctr pout allocs).prog d).Executes runs X) (hadm : X.Admitted)
    {ld : E} {t : Th G B D pin ppart pctr pout allocs} {ls : List Loc} {x : Val} {n v : Nat}
    (hld : X.ev ld = .own t (t, 10) 0 (.acc ⟨ls, .read .weak .ret x⟩))
    (hb : ((launch G B D pin ppart pctr pout allocs).env d t.1 t.2).bytes (.sp .global) 4 4 (pin + 4 * t.1) = some ls)
    (hv : v < 2 ^ 32) (hinit : ∀ j l, ls[j]? = some l →
      (launch G B D pin ppart pctr pout allocs).init d l = .num (v / 256 ^ j % 256))
    (hn : Loaded 4 x n) : n = v := by
  obtain ⟨-, hG, -, hB⟩ := KLaunch.line_shape hℓ
  have hD := KDecoded.is_of decoded hd
  obtain ⟨L, hL⟩ := ctr_L hd hℓ h2
  have hap := hdis
  simp only [Apart, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    List.Pairwise.nil, and_true] at hap
  have hc := cta_lt t
  have hlen : ls.length = 4 := bytes_length hb
  have hsrc : ∀ w l, X.rf w l ld → X.IsInit w := fun w l hrf => by
    by_contra hwi
    obtain ⟨hw, -, hwl, hrl⟩ := hadm.wf.rf_wf w l ld hrf
    have hl : Byte (launch G B D pin ppart pctr pout allocs) (pin + 4 * t.1) l :=
      bytes_loc hD _ hb (by simpa [Exec.In, Exec.fp, Ev.fp, hld] using hrl)
    rcases region hd hG hB hrun hx hadm hℓ hdis h1 hL hz h0 (.inr hw) hwi hwl with ⟨-, hnw⟩ | ⟨hnw, -⟩ |
      ⟨t', _, _, -, -, hbw⟩ | ⟨_, _, -, -, -, hbw⟩ | ⟨_, _, _, _, _, hwe, -, -, -, -, -⟩ | ⟨t', _, _, -, -, hbw⟩
    · exact absurd hw hnw
    · exact absurd hw hnw
    · obtain ⟨q, hq, q', hq', he⟩ := byte_meet hbw hl
      have := cta_lt t'; omega
    · obtain ⟨q, hq, q', hq', he⟩ := byte_meet hbw hl; omega
    · simp [Exec.Writes, Exec.acc?, hwe, Op.writes] at hw
    · obtain ⟨q, hq, q', hq', he⟩ := byte_meet hbw hl; omega
  obtain ⟨y, rfl, hy2⟩ := load_of_inits hx.upTo hadm hld hinit hsrc
  rw [hlen] at hy2
  simp only [Loaded] at hn
  omega

end Thm

#print axioms ev_shape
#print axioms counted
#print axioms input_read

end Lachesis.LastArriver
