import Proofs.Kit.Launch

/-!
# Kernel proofs: what a host gives a kernel

PTX defines no host allocation (`Front/Kernel.lean`): which global allocations a launch holds, their bytes and which of
them an argument points into are the launch's premises. A kernel's contract states them in these words, over
the launch alone:
* `KLaunch.arg`: an argument, by its parameter's position; a field of a parameter struct is `Nat.field`.
* `KLaunch.Buffer`: `n` bytes from an address lie in one allocation; `KLaunch.Written`: and the host wrote each of them
  before the launch (none leftover, S:4177–4179); `KLaunch.Holds`: the host wrote a number there; `KLaunch.word`: the
  number the host wrote in four bytes, an array's `int`.
* `Apart`: two address ranges share no byte.

What they give: a written byte, and a parameter's, starts as a number (`KLaunch.Written.init`, `KLaunch.init_param`), a parameter's byte its argument's (`KLaunch.init_arg`); where a decode declares only parameters outside `.shared`, an address below the shared window names no variable's byte (`KDecoded.generic_none`). A thread's special registers are the model's (`KLaunch.sreg`).
-/

namespace Lachesis.Front

/-- The launch's argument for parameter `i` (`0` past the arguments). -/
def KLaunch.arg (ℓ : KLaunch) (i : Nat) : Nat := ℓ.args.getD i 0

/-- The `w` bytes at byte offset `o` of a parameter's number, least significant first (`KLaunch.init`): a struct's
field. -/
def _root_.Nat.field (a o w : Nat) : Nat := a / 256 ^ o % 256 ^ w

/-- **A buffer**: the `n` bytes from address `p` lie in one allocation the launch holds. -/
def KLaunch.Buffer (ℓ : KLaunch) (p n : Nat) : Prop :=
  ∃ A ∈ ℓ.allocs, A.base ≤ p ∧ p + n ≤ A.base + A.size

/-- **A written buffer**: a buffer each of whose bytes the host wrote before the launch. -/
def KLaunch.Written (ℓ : KLaunch) (p n : Nat) : Prop :=
  ∃ A ∈ ℓ.allocs, A.base ≤ p ∧ p + n ≤ A.base + A.size ∧ ∀ j < n, (A.init (p - A.base + j)).isSome

/-- The host wrote the number `v` in the `k` bytes from address `p`, least significant first, in one allocation. -/
def KLaunch.Holds (ℓ : KLaunch) (p k v : Nat) : Prop :=
  ∃ A ∈ ℓ.allocs, A.base ≤ p ∧ p + k ≤ A.base + A.size ∧
    ∀ j < k, (A.init (p - A.base + j)).map Fin.val = some (v / 256 ^ j % 256)

/-- The number the host wrote in the four bytes from address `p`, least significant first, read off the allocation
holding them (0 where none holds them or a byte is unwritten; `Written` says when a load returns it): an `int` of an
array the host passes, such as a batch's offset. -/
def KLaunch.word (ℓ : KLaunch) (p : Nat) : Nat :=
  ((ℓ.allocs.find? fun A => A.base ≤ p ∧ p + 4 ≤ A.base + A.size).map fun A =>
    ((List.range 4).map fun j => ((A.init (p - A.base + j)).map Fin.val).getD 0 * 256 ^ j).sum).getD 0

/-- The `n` bytes from `p` and the `m` bytes from `q` share no address. -/
def Apart (p n q m : Nat) : Prop := p + n ≤ q ∨ q + m ≤ p

/-- **A byte the host wrote starts as a number**: the byte an address in a written range names (`allocLoc`), the
allocations disjoint (`Admits`). -/
theorem KLaunch.Written.init {ℓ : KLaunch} {d : KDecoded} (ha : ℓ.Admits d) {p n x : Nat} {l : Loc}
    (hw : ℓ.Written p n) (hx : p ≤ x ∧ x < p + n) (hl : ℓ.allocLoc 1 x = some l) : ℓ.init d l ≠ .leftover := by
  obtain ⟨a, A, hA, h1, h2, rfl⟩ := allocLoc_byte hl
  obtain ⟨A', hA', h1', h2', hs⟩ := hw
  obtain ⟨a', ha'⟩ := List.mem_iff_getElem?.1 hA'
  obtain rfl : a' = a := by
    by_contra hne
    rcases ha.2.2.2.2.2.1 a' a A' A ha' hA hne with h | h <;> omega
  rw [ha'] at hA; cases hA
  exact init_alloc ha' (by simpa [show p - A.base + (x - p) = x - A.base by omega] using hs (x - p) (by omega))

/-- **A parameter's byte starts as a number**: its argument's, or its declared value's. -/
theorem KLaunch.init_param (ℓ : KLaunch) {d : KDecoded} {q : Var} (hq : q ∈ d.params) (b : Nat) :
    ℓ.init d (.byte q.name none b) ≠ .leftover := by
  simp only [KLaunch.init, Loc.init]
  split
  · simp
  · have hv : q ∈ d.V.vars := (List.mem_filter.1 hq).1
    obtain ⟨x, hx⟩ : ∃ x, d.V.vars.find? (·.name == q.name) = some x :=
      Option.isSome_iff_exists.1 (List.find?_isSome.2 ⟨q, hv, by simp⟩)
    simp [hx]

/-- **A parameter's byte**: byte `b` of a parameter of the decode, below its size. -/
def KDecoded.ParamByte (d : KDecoded) (l : Loc) : Prop := ∃ q ∈ d.params, ∃ b < q.size, l = .byte q.name none b

/-- A parameter's byte starts as a number (`KLaunch.init_param`). -/
theorem KDecoded.ParamByte.init (ℓ : KLaunch) {d : KDecoded} {l : Loc} (h : d.ParamByte l) : ℓ.init d l ≠ .leftover := by
  obtain ⟨q, hq, b, -, rfl⟩ := h
  exact ℓ.init_param hq b

/-- **Parameter `i`'s argument is found by its name**, the parameters' names distinct (`Admits`: one argument per
parameter). -/
theorem KLaunch.find_param {ℓ : KLaunch} {d : KDecoded} (ha : ℓ.Admits d) (hn : (d.params.map (·.name)).Nodup)
    {i : Nat} {q : Var} (hq : d.params[i]? = some q) :
    (d.params.zip ℓ.args).find? (·.1.name == q.name) = some (q, ℓ.arg i) := by
  have hlen : ℓ.args.length = d.params.length := ha.2.2.1
  unfold KLaunch.arg
  generalize d.params = ps at hlen hn hq
  generalize ℓ.args = as at hlen
  induction ps generalizing i as with
  | nil => simp at hq
  | cons p ps ih =>
    obtain _ | ⟨a, as⟩ := as
    · simp at hlen
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hn
    rcases i with _ | i
    · simp only [List.getElem?_cons_zero, Option.some.injEq] at hq
      subst hq
      simp
    · simp only [List.getElem?_cons_succ] at hq
      have hne : (p.name == q.name) = false := by
        simpa using fun h => hn.1 ⟨q, List.mem_of_getElem? hq, h.symm⟩
      simp only [List.zip_cons_cons, List.find?_cons, hne, List.getD_cons_succ]
      apply ih
      all_goals first | exact hn.2 | exact hq | simpa using hlen

/-- **A parameter's byte starts as its argument's**: byte `b` of parameter `i` as byte `b` of `ℓ.arg i`
(`KLaunch.init`'s parameter arm). -/
theorem KLaunch.init_arg {ℓ : KLaunch} {d : KDecoded} (ha : ℓ.Admits d) (hn : (d.params.map (·.name)).Nodup)
    {i : Nat} {q : Var} (hq : d.params[i]? = some q) (b : Nat) :
    ℓ.init d (.byte q.name none b) = .num (ℓ.arg i / 256 ^ b % 256) := by
  simp [KLaunch.init, Loc.init, KLaunch.find_param ha hn hq, bits, pow_mul]

/-- **A parameter's whole bytes hold its argument** (`Admits`: each argument within its parameter's bytes). -/
theorem KLaunch.field_arg {ℓ : KLaunch} {d : KDecoded} (ha : ℓ.Admits d) {i : Nat} {q : Var}
    (hq : d.params[i]? = some q) : (ℓ.arg i).field 0 q.size = ℓ.arg i := by
  have hlen : ℓ.args.length = d.params.length := ha.2.2.1
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 hq
  have hm : (d.params[i], ℓ.args[i]'(by omega)) ∈ d.params.zip ℓ.args :=
    List.mem_iff_getElem.2 ⟨i, by simp [List.length_zip]; omega, by simp⟩
  have harg : ℓ.arg i = ℓ.args[i]'(by omega) := by simp [KLaunch.arg, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (h := (by omega : i < ℓ.args.length))]
  rw [Nat.field, pow_zero, Nat.div_one, harg]
  exact Nat.mod_eq_of_lt (ha.2.2.2.1 _ _ hm)

/-- A thread's special registers (`sregOf`, the model's). -/
def KLaunch.sreg (ℓ : KLaunch) (d : KDecoded) (t : Fin ℓ.nctas × Fin ℓ.nthreads) : PTX.SReg → Nat :=
  sregOf (ℓ.clusters) ℓ.block ℓ.gridid t.1 (ℓ.env d t.1 t.2)

/-- A decode that declares only parameters outside `.shared` declares no variable in another space. -/
theorem KDecoded.locate_none {d : KDecoded} {ps : List Var} (hv : d.V.vars.filter (·.space != .shared) = ps)
    (hps : ∀ q ∈ ps, q.space = .param) {sp : Space} (hp : sp ≠ .param) (hs : sp ≠ .shared) (cta tid al m : Nat) :
    d.V.locate cta tid sp al m = none := by
  cases hl : d.V.locate cta tid sp al m with
  | none => rfl
  | some l =>
    unfold Vars.locate at hl
    obtain ⟨v, hv', -⟩ := List.exists_of_findSome?_eq_some hl
    obtain ⟨hmem, hsp⟩ := List.mem_filter.1 hv'
    have := hps v (hv ▸ List.mem_filter.2 ⟨hmem, by cases sp <;> cases hvs : v.space <;> simp_all⟩)
    cases sp <;> simp_all

/-- **An address below the shared window names no variable's byte** in a decode that declares only parameters outside
`.shared` (S:5652–5661: a generic address outside the shared and local windows is a global one). -/
theorem KDecoded.generic_none {d : KDecoded} {ps : List Var} (hv : d.V.vars.filter (·.space != .shared) = ps)
    (hps : ∀ q ∈ ps, q.space = .param) {n : Nat} (hn : n < sharedGeneric) (dyn c t : Nat)
    {K : Clusters} : (d.vars dyn).locateIn K c t .generic 1 n = none := by
  have h1 : ¬(sharedGeneric ≤ n ∧ n - sharedGeneric < PTX.vol K.shape * PTX.ctaSharedWindow) := by omega
  have h2 : ¬(localGeneric ≤ n ∧ n - localGeneric < slotSpace) := by simp only [localGeneric, sharedGeneric] at hn ⊢; omega
  simp only [Vars.locateIn_generic, h1, h2, ite_false, d.vars_locate _ (sp := .global) (by decide),
    KDecoded.locate_none hv hps (sp := .global) (by decide) (by decide)]

/-- **A `.global` address names an allocation's byte, or nothing**, in a decode that declares only parameters outside
`.shared` (no `.global` variable; D-PWIN). -/
theorem KDecoded.global_alloc {ℓ : KLaunch} {d : KDecoded} {ps : List Var}
    (hv : d.V.vars.filter (·.space != .shared) = ps) (hps : ∀ q ∈ ps, q.space = .param) {c t al m : Nat} {l : Loc}
    (h : (ℓ.env d c t).locate (.sp .global) al m = some l) : ℓ.allocLoc al m = some l := by
  have hn : (d.vars ℓ.dyn).locateIn (ℓ.clusters) c t (.sp .global) al m = none := by
    simp only [Vars.locateIn, d.vars_locate _ (sp := .global) (by decide),
      KDecoded.locate_none hv hps (sp := .global) (by decide) (by decide)]
  simpa only [KLaunch.env, Front.threadEnv, KLaunch.locate, hn] using h

/-- **An allocation's byte is its address's**: the allocation holding the address, at the address's offset. -/
theorem KLaunch.allocLoc_heap {ℓ : KLaunch} {al n : Nat} {l : Loc} (h : ℓ.allocLoc al n = some l) :
    ∃ k A, ℓ.allocs[k]? = some A ∧ A.base ≤ n ∧ l = .heap k (n - A.base) := by
  obtain ⟨k, A, ha, hb, -, e⟩ := allocLoc_byte h
  exact ⟨k, A, ha, hb, e⟩

/-- **One address per allocation byte.** -/
theorem KLaunch.allocLoc_inj {ℓ : KLaunch} {al al' n n' : Nat} {l : Loc} (h : ℓ.allocLoc al n = some l)
    (h' : ℓ.allocLoc al' n' = some l) : n = n' := by
  obtain ⟨k, A, hA, hb, rfl⟩ := KLaunch.allocLoc_heap h
  obtain ⟨k', A', hA', hb', he⟩ := KLaunch.allocLoc_heap h'
  simp only [Loc.heap.injEq] at he
  obtain ⟨rfl, ho⟩ := he
  rw [hA] at hA'
  cases hA'
  omega

/-- **A parameter's argument is found by its name**, the launch giving one argument per parameter (`Admits`). -/
theorem KLaunch.find_arg {ℓ : KLaunch} {d : KDecoded} (ha : ℓ.Admits d) {q : Var} (hq : q ∈ d.params) :
    ∃ q' a, (d.params.zip ℓ.args).find? (·.1.name == q.name) = some (q', a) := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hq
  have hlen : ℓ.args.length = d.params.length := ha.2.2.1
  have hmem : (d.params[i], ℓ.args[i]'(by omega)) ∈ d.params.zip ℓ.args :=
    List.mem_iff_getElem.2 ⟨i, by simp [List.length_zip]; omega, by simp⟩
  have hs : ((d.params.zip ℓ.args).find? (·.1.name == d.params[i].name)).isSome :=
    List.find?_isSome.2 ⟨_, hmem, beq_self_eq_true _⟩
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 hs
  exact ⟨x.1, x.2, hx⟩

end Lachesis.Front
