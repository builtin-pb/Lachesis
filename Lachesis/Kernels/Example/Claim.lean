import Kernels.Example.Contract
import Kernels.Adam.Flow.Private
import Proofs.Exist.Decoded
import Proofs.Kit.Flow.Arith

/-!
# The claim about `increment`, and its proof

Each thread owns one element, or none. So the proof needs three things: what each thread owns (`Own`), that no two own the same byte (`Own.unique`), and one walk through the text that touches nothing else (`thread`). `private_safe` makes safety of them.
-/

namespace Lachesis.Example

open Front Flow

variable {ℓ : KLaunch} {t u : Fin ℓ.nctas × Fin ℓ.nthreads} {l : Loc}

/-! ## What each thread owns -/

/-- The thread's number in the launch, which is its element's. -/
def index (ℓ : KLaunch) (t : Fin ℓ.nctas × Fin ℓ.nthreads) : Nat := t.1 * ℓ.block.1 + t.2

/-- The four bytes of the thread's element, if it has one. -/
def Own (ℓ : KLaunch) (t : Fin ℓ.nctas × Fin ℓ.nthreads) (l : Loc) : Prop :=
  index ℓ t < ℓ.arg 1 ∧ ∃ j < 4, ℓ.allocLoc 1 (ℓ.arg 0 + 4 * index ℓ t + j) = some l

theorem Contract.cta (hc : Contract ℓ) (x : Fin ℓ.nctas) : x.val < ℓ.grid.1 := by
  simpa [KLaunch.nctas, PTX.vol, hc.grid] using x.isLt

theorem Contract.tid (hc : Contract ℓ) (x : Fin ℓ.nthreads) : x.val < ℓ.block.1 := by
  simpa [KLaunch.nthreads, PTX.vol, hc.block] using x.isLt

theorem Contract.index_lt (hc : Contract ℓ) (t) : index ℓ t < 2^32 := by
  have ht := hc.tid t.2
  have := Nat.mul_le_mul_right ℓ.block.1 (Nat.succ_le_of_lt (hc.cta t.1))
  have := hc.threads
  unfold index
  rw [Nat.succ_mul] at *
  omega

theorem Own.unique (hc : Contract ℓ) (h : Own ℓ t l) (h' : Own ℓ u l) : t = u := by
  obtain ⟨_, j, hj, h⟩ := h
  obtain ⟨_, k, hk, h'⟩ := h'
  have := KLaunch.allocLoc_inj h h'
  obtain ⟨a, b⟩ := divmod_eq (hc.tid t.2) (hc.tid u.2) (show index ℓ t = index ℓ u by omega)
  exact Prod.ext (Fin.ext a) (Fin.ext b)

/-! ## The walk

The numbers the text computes with are named by `values`; `Segment.check` runs the text on their names, in Lean's kernel. It is told which way the branch goes and which loads and stores to expect. -/

def values (ℓ : KLaunch) (t : Fin ℓ.nctas × Fin ℓ.nthreads) : Valuation
  | 0 => t.1
  | 1 => ℓ.block.1
  | 2 => t.2
  | 3 => ℓ.arg 0
  | _ => ℓ.arg 1

def i : Term := .ternary (.madLo 32) (.var 0) (.var 1) (.var 2)
def address : Term := .disp (.binary (.add 64) (.var 3) (.binary (.mulWide 32 false) i (.lit 4))) 64 0

/-- The registers that hold `%ctaid.x`, `%ntid.x` and `%tid.x` as the thread starts. -/
def initial : Bindings := [(0, some (.var 0)), (1, some (.var 1)), (2, some (.var 2))]

def params : List Transfer :=
  [.load (.sp .param) 8 (.lit 262144) (some (.var 3)), .load (.sp .param) 4 (.lit 524288) (some (.var 4))]

def element : List Transfer := [.load (.sp .global) 4 address none, .store (.sp .global) 4 address]

/-- The thread has an element (`has`), or branches to the end. -/
def branch (has : Bool) : Rules := [(.binary (.setp .ge 32 false) i (.var 4), .lit (!has).toNat)]

/-- Line 14 is `ret`. -/
def walk (d : KDecoded) (has : Bool) : Bool :=
  Segment.check d.body.toArray (simplify (branch has)) 0 14 (fun pc _ => pc == 14) 14 0 initial
    (params ++ if has then element else [])

/-! ## What Lean's kernel reads off the decoded text -/

structure Decoded (d : KDecoded) : Prop where
  peers : d.peers = false
  registers : d.sregs = [.ctaid .x, .ntid .x, .tid .x]
  params : d.params.map (fun q => (q.base, q.size, q.align)) = [(262144, 8, 8), (524288, 4, 4)]
  names : (d.params.map (·.name)).Nodup
  apart : ∀ q ∈ d.params, ∀ v ∈ d.params, v ≠ q → v.base + v.size ≤ q.base ∨ q.base + q.size ≤ v.base
  only : d.V.vars.filter (·.space != .shared) = d.params
  calm : ∀ l ∈ d.body, l.2.calm = true
  windows : ∀ l ∈ d.body, windows l.2 = true
  ret : d.body[14]? = some (none, .exit)
  walk : ∀ has, walk d has = true

theorem decoded : Decoded text.program := by
  constructor <;> decide +kernel

/-! ## The arithmetic, and each access -/

theorem i_eval (hc : Contract ℓ) : i.eval (values ℓ t) = index ℓ t :=
  Nat.mod_eq_of_lt (hc.index_lt t)

theorem small {d : KDecoded} (hd : Decoded d) (ha : ℓ.Admits d) : ℓ.arg 0 < 2^64 ∧ ℓ.arg 1 < 2^32 := by
  have size {j : Nat} {q : Var} (hq : d.params[j]? = some q) : ℓ.arg j < 256 ^ q.size :=
    ha.sizes _ _ (List.mem_of_find?_eq_some (KLaunch.find_param ha hd.names hq))
  have get {j : Nat} {x : Nat × Nat × Nat} (hj : [(262144, 8, 8), (524288, 4, 4)][j]? = some x) :
      ℓ.arg j < 256 ^ x.2.1 := by
    rw [← hd.params, List.getElem?_map] at hj
    obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.mp hj
    exact size hq
  exact ⟨get (j := 0) rfl, get (j := 1) rfl⟩

theorem params_ok {d : KDecoded} (hd : Decoded d) (ha : ℓ.Admits d) :
    ∀ a ∈ params, a.Ok (ℓ.env d t.1 t.2) (values ℓ t) (Inputs ℓ d) (Private d (Own ℓ t)) := by
  obtain ⟨h0, h1⟩ := small hd ha
  have load {j p s : Nat} {v : Value} (hs : 0 < s)
      (hj : [(262144, 8, 8), (524288, 4, 4)][j]? = some (p, s, s))
      (hf : Fits (values ℓ t) v ((ℓ.arg j).field 0 s)) :
      Transfer.Ok (ℓ.env d t.1 t.2) (values ℓ t) (Inputs ℓ d) (Private d (Own ℓ t)) (.load (.sp .param) s (.lit p) v) := by
    rw [← hd.params, List.getElem?_map] at hj
    obtain ⟨q, hq, he⟩ := Option.map_eq_some_iff.mp hj
    simp only [Prod.mk.injEq] at he
    exact Inputs.load (o := 0) hq (hd.apart q (List.mem_of_getElem? hq)) hs (by simp [he]) (by simp)
      (by omega) (by simp [Term.eval, he]) hf
  simp only [params, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨load (j := 0) (by decide) rfl (fits_term.mpr (by simp [Term.eval, values, Nat.field]; omega)),
    load (j := 1) (by decide) rfl (fits_term.mpr (by simp [Term.eval, values, Nat.field]; omega))⟩

theorem element_ok {d : KDecoded} (hd : Decoded d) (hc : Contract ℓ) (ha : ℓ.Admits d) (h : index ℓ t < ℓ.arg 1) :
    ∀ a ∈ element, a.Ok (ℓ.env d t.1 t.2) (values ℓ t) (Inputs ℓ d) (Private d (Own ℓ t)) := by
  have hi := hc.index_lt t
  have hal := hc.aligned
  have he : address.eval (values ℓ t) = ℓ.arg 0 + 4 * index ℓ t := by
    obtain ⟨A, hA, _, hend, _⟩ := hc.array
    have := ha.below _ hA
    simp only [address, Term.eval, i_eval hc, a_wide hi (by decide : 4 < 2^32), a_add, values, ofInt]
    omega
  have hb := Env.elems_alloc ha hd.only (param_space d) t.1 t.2 (k := 4) (m := 1)
    (n := ℓ.arg 0 + 4 * index ℓ t) (by decide) (KLaunch.Buffer.sub (KLaunch.Written.buffer hc.array) (by omega) (by omega)) (by omega)
  rw [Env.elems_one, Option.isSome_map] at hb
  obtain ⟨fp, hfp⟩ := Option.isSome_iff_exists.mp hb
  have own : ∀ l ∈ fp, Own ℓ t l := by
    intro l hl
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hl
    obtain ⟨hlen, hget⟩ := Env.bytes_get hfp
    obtain ⟨_, _⟩ := List.getElem?_eq_some_iff.mp hj
    exact ⟨h, j, by omega, KDecoded.global_alloc hd.only (param_space d) (hget _ _ hj)⟩
  simp only [element, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true,
    Transfer.Ok, he, hfp, Option.some.injEq, exists_eq_left']
  refine ⟨fun _ _ _ _ => ⟨?_, fits_unknown _ _⟩, fun _ => ?_⟩
  all_goals
    simp only [Private, List.mem_singleton, forall_eq]
    intro _ _ he
    cases he
    intro l hl
  · exact ⟨fun _ => .inr ⟨own l hl, rfl⟩, fun h => by cases h⟩
  · exact ⟨(fun h => by cases h), fun _ => own l hl⟩

/-- Every thread goes from its first line to `ret` in at most 15 steps, and touches its own element alone. -/
theorem thread {d : KDecoded} (hd : Decoded d) (hc : Contract ℓ) (ha : ℓ.Admits d) :
    BoundedFrom (ℓ.env d t.1 t.2) (Inputs ℓ d) (Private d (Own ℓ t)) 15 (ℓ.env d t.1 t.2).start := by
  have code := (ℓ.kenv d t.1 t.2).code
  have window : (ℓ.env d t.1 t.2).window = 0 := by
    change ℓ.clusters.rank t.1 * PTX.ctaSharedWindow = 0
    rw [KLaunch.clusters, hc.cluster, Clusters.rank_one, Nat.zero_mul]
  refine Segment.sound (n := 1) (ρ := values ℓ t) (b := initial) (stop := 14) (cut := fun pc _ => pc == 14)
    (reduce := simplify (branch (decide (index ℓ t < ℓ.arg 1))))
    (ts := params ++ if decide (index ℓ t < ℓ.arg 1) then element else [])
    ?_ (Rules.Correct.sound ?_) ?_ (by simp [Private]) ?_ ?_
  · rw [window, code]
    exact hd.walk _
  · intro r hr
    obtain rfl := List.mem_singleton.mp hr
    have := hc.index_lt t
    have := (small hd ha).2
    simp only [Term.eval, i_eval hc, a_geu, values, ind, Nat.mod_eq_of_lt, *]
    by_cases h : index ℓ t < ℓ.arg 1 <;> simp [h]
  · apply holds_bank
    have hb : t.1.val < 2^32 := (hc.cta t.1).trans (ha.grid.1.trans (by decide))
    have ht := hc.tid t.2
    have := ha.block.1
    simp only [initial, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    simp only [Env.start, (ℓ.kenv d t.1 t.2).initial, hd.registers]
    refine ⟨⟨_, congrArg some (Nat.mod_eq_of_lt (hc.cta t.1)), fits_term.mpr rfl⟩, ⟨_, rfl, fits_term.mpr rfl⟩,
      ⟨_, congrArg some (Nat.mod_eq_of_lt ht), fits_term.mpr rfl⟩⟩
  · intro a h
    rcases List.mem_append.mp h with h | h
    · exact params_ok hd ha a h
    · by_cases has : index ℓ t < ℓ.arg 1
      · exact element_ok hd hc ha has a (by simpa [has] using h)
      · simp [has] at h
  · intro z _ hz _
    exact .exit (by rw [code, eq_of_beq hz]; exact hd.ret) (by simp [Private])

/-! ## The claim -/

theorem safe (ha : ℓ.Admits text.program) (hc : Contract ℓ) : (ℓ.prog text.program).Safe :=
  private_safe (Own ℓ) 15 ha decoded.only decoded.names decoded.calm decoded.windows
    (fun _ _ h => by
      obtain ⟨h, j, hj, hl⟩ := h
      exact hc.array.init ha (by omega) hl)
    (fun _ _ _ => Own.unique hc)
    (fun _ _ h => by
      obtain ⟨_, _, _, hl⟩ := h
      obtain ⟨_, _, _, _, rfl⟩ := KLaunch.allocLoc_heap hl
      rintro ⟨_, _, _, _, h⟩
      cases h)
    (fun _ => thread decoded hc ha)

/-- No barrier and no tensor map: nothing else is asked of a launch for a run to exist. -/
theorem fit (hc : Contract ℓ) : Exist.Fit (ℓ.prog text.program) := by
  have calm := decoded.calm
  refine Exist.fit_of_decoded text.decoded hc.cluster decoded.peers ?_ ?_ ?_ ?_
  · exact fun _ _ _ _ _ _ _ _ h => (Bool.false_ne_true (calm _ (List.mem_of_getElem? h))).elim
  · exact fun _ _ _ _ _ h => (Bool.false_ne_true (calm _ h)).elim
  · simp [Realizable.Elements, hc.maps]
  · intro _ _ _ _ _ _ _ _ _
    refine ⟨fun _ _ _ h => (Bool.false_ne_true (calm _ (List.mem_of_getElem? h))).elim, ?_⟩
    intro _ _ hv _ hu
    rw [(valid_calm calm hv).1] at hu
    cases hu

/-- The text decodes, a launch meets the contract, and every launch that meets it is safe and has a complete run. -/
theorem claim : KernelClaim text fun ℓ _ => Contract ℓ :=
  ⟨_, text.decoded, by decide +kernel, ⟨sample, sample_admits, sample_contract⟩,
    fun _ ha hc => ⟨safe ha hc, Exist.realizable_of_safe (fit hc) (safe ha hc)⟩⟩

#print axioms claim

end Lachesis.Example
