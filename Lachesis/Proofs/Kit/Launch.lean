import Proofs.Kit.Participants
import Front.Prog
import Proofs.Kit.Step
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.Linarith

/-!
# Kernel proofs: a launch's thread environment as an abstract one

A kernel proof reads a thread's environment (`KLaunch.env`) through a few facts only, stated once here (`KEnv`), so
its thread lemmas are over an abstract environment: the decoded body, the special registers the launch initializes,
the entry line, the bytes the kernel's parameters occupy in the
`.param` window (`KDecoded.bytes`, a property of the decode alone, decided once per kernel). `KLaunch.kenv` proves
them of every launch's every thread.

An allocation's bytes depend on the launch: `bytes_alloc` gives them for an aligned access inside one allocation, where
no variable or parameter lies; an allocation's byte names its allocation and offset (`allocLoc_byte`, `allocLoc_inj`,
the locations distinguished by allocation index), and starts with the allocation's contents (`init_alloc`).

A launch's program meets the launch premise (`Prog.Launch`, `KLaunch.prog_launch`), whatever its shape, its last warp
whole or partial: each thread's `ctaSize` is 32 for each warp of its CTA,
its `cluSize` its cluster's threads, `KLaunch.cluster` CTAs' worth. Of the contract (`KLaunch.Admits`) only this is
needed: the clusters tile the grid (`KLaunch.Admits.tiles`), so a cluster holds a CTA of each rank and no other
(`Clusters.cta_spec`, `Clusters.cta_rank`, `Clusters.card`).
-/

namespace Lachesis

deriving instance DecidableEq for Instr
deriving instance DecidableEq for Front.Var

end Lachesis

namespace Lachesis.Front

set_option linter.unusedSectionVars false

/-! ## Addresses -/

/-- `Vars.locateIn`'s generic arm with its windows written out. -/
theorem Vars.locateIn_generic (V : Vars) (K : Clusters) (cta tid k n : Nat) :
    V.locateIn K cta tid .generic k n =
      if sharedGeneric ≤ n ∧ n - sharedGeneric < PTX.vol K.shape * PTX.ctaSharedWindow then
        V.locate (K.cta cta ((n - sharedGeneric) / PTX.ctaSharedWindow)) tid .shared k
          ((n - sharedGeneric) % PTX.ctaSharedWindow)
      else if localGeneric ≤ n ∧ n - localGeneric < slotSpace then V.locate cta tid .local k (n - localGeneric)
      else V.locate cta tid .global k n := by
  simp only [Vars.locateIn, genericWindow, Option.bind_some]
  split_ifs <;> rfl

/-! ## Lists -/

theorem findSome?_filter {α β : Type} (p : α → Bool) (f : α → Option β) :
    ∀ l : List α, (l.filter p).findSome? f = l.findSome? fun a => if p a then f a else none
  | [] => rfl
  | a :: l => by
    by_cases h : p a
    · simp only [List.filter_cons, h, if_true, List.findSome?_cons]; rw [findSome?_filter p f l]
    · simp only [List.filter_cons, h, if_false, List.findSome?_cons, Bool.false_eq_true]
      rw [findSome?_filter p f l]

/-- `mapM` of a function giving `some` on every element. -/
theorem mapM_some {α β : Type} {f : α → Option β} {g : α → β} :
    ∀ {l : List α}, (∀ x ∈ l, f x = some (g x)) → l.mapM f = some (l.map g)
  | [], _ => rfl
  | x :: l, h => by
    rw [List.mapM_cons, h x (by simp), mapM_some fun y hy => h y (by simp [hy])]; rfl


/-- `mapM` of `some` gives the list. -/
@[simp] theorem mapM_some_self {α : Type} : ∀ (l : List α), l.mapM some = some l
  | [] => rfl
  | x :: l => by rw [List.mapM_cons, mapM_some_self l]; rfl

/-- `mapM` of a function giving something on every element gives something. -/
theorem mapM_isSome {α β : Type} {f : α → Option β} : ∀ {l : List α}, (∀ x ∈ l, (f x).isSome) → (l.mapM f).isSome
  | [], _ => rfl
  | x :: l, h => by
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (h x (by simp))
    obtain ⟨ys, hys⟩ := Option.isSome_iff_exists.1 (mapM_isSome (l := l) fun z hz => h z (List.mem_cons_of_mem _ hz))
    rw [List.mapM_cons, hy, hys]; rfl

/-- `mapM` of a function gives something where `mapM` of its results, mapped, does. -/
theorem mapM_isSome_of_map {α β γ : Type} {f : α → Option β} {g : β → γ} :
    ∀ {l : List α} {ys : List γ}, l.mapM (fun x => (f x).map g) = some ys → (l.mapM f).isSome
  | [], _, _ => rfl
  | x :: l, ys, h => by
    rw [List.mapM_cons] at h
    cases hx : f x with
    | none => simp [hx] at h
    | some y =>
      cases hl : l.mapM (fun x => (f x).map g) with
      | none => simp [hx, hl] at h
      | some zs =>
        obtain ⟨ys', hys'⟩ := Option.isSome_iff_exists.1 (mapM_isSome_of_map hl)
        rw [List.mapM_cons, hx, hys']; rfl

/-- `mapM` under a function giving at least what another gives. -/
theorem mapM_of_imp {α β : Type} {f g : α → Option β} (h : ∀ x y, f x = some y → g x = some y) :
    ∀ {l : List α} {ys : List β}, l.mapM f = some ys → l.mapM g = some ys
  | [], _, hl => hl
  | x :: l, ys, hl => by
    rw [List.mapM_cons] at hl ⊢
    cases hfx : f x with
    | none => simp [hfx] at hl
    | some y =>
      cases hfl : l.mapM f with
      | none => simp [hfx, hfl] at hl
      | some ys' =>
        simp only [hfx, hfl, Option.bind_eq_bind, Option.bind_some, Option.pure_def] at hl
        rw [h x y hfx, mapM_of_imp h hfl]; exact hl

/-- `findSome?` of a list one element of which alone gives a value. -/
theorem findSome?_unique {α β : Type} {f : α → Option β} {a : α} {x : β} (hfa : f a = some x) :
    ∀ {l : List α}, a ∈ l → (∀ k ∈ l, k ≠ a → f k = none) → l.findSome? f = some x
  | [], h, _ => by simp at h
  | k :: l, h, ho => by
    by_cases hk : k = a
    · subst hk; simp [List.findSome?, hfa]
    · have hl : a ∈ l := by
        rcases List.mem_cons.1 h with h | h
        · exact absurd h.symm hk
        · exact h
      simp only [List.findSome?, ho k List.mem_cons_self hk]
      exact findSome?_unique hfa hl fun k' hk' hne => ho k' (List.mem_cons_of_mem _ hk') hne

/-! ## The decode's own bytes -/

/-- A grid-wide variable's or parameter's byte does not depend on the thread asking. -/
theorem Vars.locate_nonshared (V : Vars) {sp : Space} (h : sp ≠ .shared) (hl : sp ≠ .local) (c t c' t' al n : Nat) :
    V.locate c t sp al n = V.locate c' t' sp al n := by
  unfold Vars.locate
  rw [findSome?_filter, findSome?_filter]
  congr 1; funext v
  cases sp <;> cases hv : v.space <;> simp_all

/-- **The launch's dynamic shared bytes size the `.extern .shared` array alone** (`KDecoded.vars`): a lookup in any
other space is the decode's. -/
theorem KDecoded.vars_locate (d : KDecoded) (n : Nat) {sp : Space} (h : sp ≠ .shared) (c t al m : Nat) :
    (d.vars n).locate c t sp al m = d.V.locate c t sp al m := by
  unfold KDecoded.vars Vars.locate
  rw [findSome?_filter, findSome?_filter, List.findSome?_map]
  congr 1; funext v
  dsimp only [Function.comp_def]
  by_cases hv : v.space = .shared ∧ d.ext = some v.name
  · simp only [hv, and_self, ↓reduceIte]; cases sp <;> simp_all
  · simp only [hv, ↓reduceIte]

/-- The launch's `.shared` variables: the decode's, the `.extern .shared` array (`KDecoded.ext`) `n` bytes long. -/
theorem KDecoded.vars_shared (d : KDecoded) (n : Nat) :
    (d.vars n).vars.filter (·.space == .shared) =
      (d.V.vars.filter (·.space == .shared)).map fun v => if d.ext = some v.name then { v with size := n } else v := by
  unfold KDecoded.vars
  dsimp only
  rw [List.filter_map]
  have hp : ∀ v ∈ d.V.vars, ((·.space == Space.shared) ∘ fun v : Var =>
      if v.space = .shared ∧ d.ext = some v.name then { v with size := n } else v) v = (v.space == .shared) := by
    intro v _; by_cases h : v.space = .shared ∧ d.ext = some v.name <;> simp [h]
  rw [List.filter_congr hp]
  refine List.map_congr_left fun v hv => ?_
  have hs : v.space = .shared := by simpa using (List.mem_filter.1 hv).2
  simp [hs]

/-- **A kernel naming no `.extern .shared` array reads no dynamic shared bytes**: its variables are the decode's at
every size. -/
theorem KDecoded.vars_none {d : KDecoded} (h : d.ext = none) (n : Nat) : d.vars n = d.V := by
  unfold KDecoded.vars; simp [h]

/-- **Nor does its launch**: the program is the same at every size of dynamic shared memory. -/
theorem KLaunch.prog_dyn {d : KDecoded} (h : d.ext = none) (ℓ : KLaunch) (n : Nat) :
    ({ ℓ with dyn := n } : KLaunch).prog d = ℓ.prog d := by
  have hl : ({ ℓ with dyn := n } : KLaunch).locate d = ℓ.locate d := by
    funext c t w al m
    simp only [KLaunch.locate, KDecoded.vars_none h]
    rfl
  unfold KLaunch.prog KLaunch.env
  rw [hl]
  rfl

/-- Its launch's contract, likewise. -/
theorem KLaunch.admits_dyn {d : KDecoded} (h : d.ext = none) (ℓ : KLaunch) (n : Nat) :
    ({ ℓ with dyn := n } : KLaunch).Admits d ↔ ℓ.Admits d := by
  have e m : d.vars m = d.vars ℓ.dyn := by rw [KDecoded.vars_none h, KDecoded.vars_none h]
  constructor <;> rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩
  · exact ⟨h1, h2, h3, h4, e n ▸ h5, h6, h7, h8, h9, h10, e n ▸ h11, h12, h13⟩
  · exact ⟨h1, h2, h3, h4, by rw [show d.vars n = _ from e n]; exact h5, h6, h7, h8, h9, h10, by rw [show d.vars n = _ from e n]; exact h11, h12, h13⟩

/-- The bytes a `k`-byte access of the parameter window at offset `n` (aligned to `al`) reaches among the kernel's
parameters: `Env.bytes` over `d.V`, the same for every thread of every launch. -/
def KDecoded.bytes (d : KDecoded) (al k n : Nat) : Option (List Loc) := do
  guard (d.V.locateIn ⟨(1, 1, 1), (1, 1, 1)⟩ 0 0 (.sp .param) al n).isSome
  (List.range k).mapM fun j => d.V.locateIn ⟨(1, 1, 1), (1, 1, 1)⟩ 0 0 (.sp .param) 1 (n + j)

/-! ## The thread environment -/

/-- **What a kernel proof reads of a thread's environment**: the body, initial registers, entry and parameter bytes. -/
structure KEnv (env : Env Reg Loc) (d : KDecoded) (vals : PTX.SReg → Nat) : Prop where
  code : env.code = d.body
  initial : ∀ r, env.initial r = d.sregs[r]?.map vals
  entry : env.entry = 0
  bytes : ∀ al k n ls, d.bytes al k n = some ls → env.bytes (.sp .param) al k n = some ls
  /-- An unpaired kernel's thread has no peer (`KDecoded.paired`, `KLaunch.env`). -/
  pair : d.paired = false → env.pair = none

/-- **Every thread of every launch** is an abstract environment with these facts. -/
theorem KLaunch.kenv (ℓ : KLaunch) (d : KDecoded) (c t : Nat) :
    KEnv (ℓ.env d c t) d (sregOf (ℓ.clusters) ℓ.block ℓ.gridid c (ℓ.env d c t)) where
  code := rfl
  initial _ := rfl
  entry := rfl
  pair hp := by simp [KLaunch.env, threadEnv, hp]
  bytes al k n ls h := by
    have hl : ∀ al n l, d.V.locateIn ⟨(1, 1, 1), (1, 1, 1)⟩ 0 0 (.sp .param) al n = some l →
        (ℓ.env d c t).locate (.sp .param) al n = some l := fun al n l h => by
      have h' : (d.vars ℓ.dyn).locateIn (ℓ.clusters) c t (.sp .param) al n = some l := by
        simpa only [Vars.locateIn, d.vars_locate ℓ.dyn (sp := .param) (by decide),
          Vars.locate_nonshared d.V (sp := .param) (by decide) (by decide) c t 0 0] using h
      simp only [KLaunch.env, Front.threadEnv, KLaunch.locate, h']
    unfold KDecoded.bytes at h; unfold Env.bytes
    by_cases hg : (d.V.locateIn ⟨(1, 1, 1), (1, 1, 1)⟩ 0 0 (.sp .param) al n).isSome
    · obtain ⟨l0, hl0⟩ := Option.isSome_iff_exists.1 hg
      have hg' : ((ℓ.env d c t).locate (.sp .param) al n).isSome := by rw [hl _ _ _ hl0]; rfl
      simp only [hg, hg', guard, if_true, pure_bind] at h ⊢
      exact mapM_of_imp (fun j y hy => hl 1 (n + j) y hy) h
    · simp [hg, guard] at h

/-- A thread's `%tid` is its linear index in its CTA. -/
@[simp] theorem KLaunch.env_tid (ℓ : KLaunch) (d : KDecoded) (c t : Nat) : (ℓ.env d c t).tid = t := rfl

/-! ## Allocations -/

/-- A byte of an allocation, by its address (`KLaunch.allocLoc`), the allocations disjoint. -/
theorem allocLoc_eq (ℓ : KLaunch) {a al n : Nat} {A : Alloc} (hA : ℓ.allocs[a]? = some A) (hlo : A.base ≤ n)
    (hhi : n + al ≤ A.base + A.size) (hal : n % al = 0) (hpos : 0 < al)
    (hdis : ∀ k A', ℓ.allocs[k]? = some A' → k ≠ a → A'.base + A'.size ≤ A.base ∨ A.base + A.size ≤ A'.base) :
    ℓ.allocLoc al n = some (.heap a (n - A.base)) := by
  unfold KLaunch.allocLoc
  rw [if_pos hal]
  refine findSome?_unique (a := (A, a)) ?_ (List.mk_mem_zipIdx_iff_getElem?.2 hA) ?_
  · exact if_pos (show A.base ≤ n ∧ n < A.base + A.size by omega)
  · rintro ⟨A', k⟩ hk hne
    have hk' := List.mk_mem_zipIdx_iff_getElem?.1 hk
    have hd := hdis k A' hk' fun e => by
      subst k
      rw [hA] at hk'
      cases hk'
      exact hne rfl
    exact if_neg (show ¬(A'.base ≤ n ∧ n < A'.base + A'.size) by omega)

/-- A `k`-byte access of an allocation's bytes, aligned, where no variable or parameter is. -/
theorem bytes_alloc (ℓ : KLaunch) (d : KDecoded) (c t : Nat) {a k n : Nat} {A : Alloc} (hA : ℓ.allocs[a]? = some A)
    (hlo : A.base ≤ n) (hhi : n + k ≤ A.base + A.size) (hal : n % k = 0) (hpos : 0 < k)
    (hdis : ∀ k' A', ℓ.allocs[k']? = some A' → k' ≠ a → A'.base + A'.size ≤ A.base ∨ A.base + A.size ≤ A'.base)
    (hV : ∀ al j, j < k → (d.vars ℓ.dyn).locateIn (ℓ.clusters) c t (.sp .global) al (n + j) = none) :
    (ℓ.env d c t).bytes (.sp .global) k k n =
      some ((List.range k).map fun j => .heap a (n - A.base + j)) := by
  have hloc : ∀ al m, (d.vars ℓ.dyn).locateIn (ℓ.clusters) c t (.sp .global) al m = none →
      (ℓ.env d c t).locate (.sp .global) al m = ℓ.allocLoc al m := fun al m h => by
    simp only [KLaunch.env, Front.threadEnv, KLaunch.locate, h]
  have h0 : (ℓ.env d c t).locate (.sp .global) k n = some (.heap a (n - A.base)) := by
    rw [hloc _ _ (by simpa using hV k 0 hpos)]; exact allocLoc_eq ℓ hA hlo hhi hal hpos hdis
  have hj : ∀ j ∈ List.range k, (ℓ.env d c t).locate (.sp .global) 1 (n + j) =
      some (.heap a (n - A.base + j)) := by
    intro j hj; rw [List.mem_range] at hj
    rw [hloc _ _ (hV 1 j hj), allocLoc_eq ℓ hA (by omega) (by omega) (Nat.mod_one _) Nat.one_pos hdis,
      show n + j - A.base = n - A.base + j by omega]
  simp [Env.bytes, h0, mapM_some hj]

/-- An allocation's byte: its allocation's index and its offset there. -/
theorem allocLoc_byte {ℓ : KLaunch} {al m : Nat} {l : Loc} (h : ℓ.allocLoc al m = some l) :
    ∃ (k : Nat) (Al : Alloc), ℓ.allocs[k]? = some Al ∧ Al.base ≤ m ∧ m < Al.base + Al.size ∧
      l = .heap k (m - Al.base) := by
  unfold KLaunch.allocLoc at h
  split_ifs at h
  obtain ⟨⟨A, k⟩, hk, e⟩ := List.exists_of_findSome?_eq_some h
  dsimp only at e
  split_ifs at e with hin
  exact ⟨k, A, List.mk_mem_zipIdx_iff_getElem?.1 hk, hin.1, hin.2, (Option.some.inj e).symm⟩

/-- **Two addresses naming one allocation byte are one.** -/
theorem allocLoc_inj {ℓ : KLaunch} {m m' : Nat} {l : Loc} (h : ℓ.allocLoc 1 m = some l)
    (h' : ℓ.allocLoc 1 m' = some l) : m = m' := by
  obtain ⟨k, Al, hA, hb, -, rfl⟩ := allocLoc_byte h
  obtain ⟨k', Al', hA', hb', -, h2⟩ := allocLoc_byte h'
  obtain ⟨rfl, ho⟩ := Loc.heap.inj h2
  rw [hA] at hA'; cases hA'
  omega

/-- A byte at its instance: `none` for a grid-wide byte, a CTA for shared memory, or a thread for local memory. -/
@[simp] def Loc.ByteAt : Loc → Option (Nat × Option Nat) → Prop
  | .byte _ p _, place => p = place
  | .heap .., place => place = none
  | _, _ => False

theorem Loc.home_gridByte {l : Loc} (hb : l.ByteAt none) : l.home = 0 := by
  cases l <;> simp only [Loc.ByteAt] at hb
  case byte v p b => subst p; rfl
  case heap => rfl

theorem Vars.spaceOf_gridByte (V : Vars) {l : Loc} (hb : l.ByteAt none) :
    V.spaceOf l = .global ∨ V.spaceOf l = .param := by
  cases l <;> simp only [Loc.ByteAt] at hb
  case byte nm p b => subst p; simp only [Vars.spaceOf]; split <;> simp
  case heap k b => exact .inl rfl

/-- **An allocation's byte starts with the allocation's contents** (`KLaunch.init`). -/
theorem init_alloc {d : KDecoded} {ℓ : KLaunch} {k b : Nat} {Al : Alloc} (hA : ℓ.allocs[k]? = some Al)
    (hs : (Al.init b).isSome) : ℓ.init d (.heap k b) ≠ .leftover := by
  obtain ⟨n, hn⟩ := Option.isSome_iff_exists.1 hs
  simp [KLaunch.init, Loc.init, hA, hn]

/-- **No initial value is held** (`Val.owed`): an allocator's is all free, a warpgroup's `setmaxnreg` word has no round
open. -/
theorem KLaunch.init_owed (ℓ : KLaunch) (d : KDecoded) (l : Loc) : (ℓ.init d l).owed = false := by
  simp only [KLaunch.init, Loc.init]; repeat' split
  all_goals first | rfl | (simp [Val.owed, TmemState.init]; done)

/-- A CTA barrier word's update is no held state (`Val.owed`). -/
theorem Val.owed_getD_bar (o : Option BarState) (s : BarState) : ((o.map Val.bar).getD (.bar s)).owed = false := by
  cases o <;> rfl

/-! ## The launch's participants -/

/-- The numbers below `n` that are below `m`: those below `min m n`. -/
theorem range_filter_lt (m n : Nat) : (List.range n).filter (fun k => decide (k < m)) = List.range (min m n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.filter_append, ih]
    by_cases h : n < m
    · rw [Nat.min_eq_right (show n + 1 ≤ m by omega), Nat.min_eq_right h.le, List.range_succ]; simp [h]
    · rw [Nat.min_eq_left (show m ≤ n + 1 by omega), Nat.min_eq_left (show m ≤ n by omega)]; simp [h]

/-- The powers of two below `2 ^ j` sum to `2 ^ j - 1`. -/
theorem sum_two_pow (j : Nat) : ((List.range j).map (2 ^ ·)).sum = 2 ^ j - 1 := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih]
    have := Nat.one_le_two_pow (n := j)
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, Nat.pow_succ]
    omega

/-- A kernel thread's lanes (`Env.lanes`, its warp's 32 bits of `wgLanes`): the lanes `k` with `⌊t / 32⌋·32 + k`
below the block's threads. -/
theorem KLaunch.env_lanes (ℓ : KLaunch) (d : KDecoded) (c t : Nat) :
    (ℓ.env d c t).lanes = (((List.range 32).filter fun k => t / 32 * 32 + k < ℓ.nthreads).map (2 ^ ·)).sum := by
  have h128 : ((List.range 128).filter fun k => decide (t / 128 * 128 + k < ℓ.nthreads)) =
      (List.range 128).filter fun k => decide (k < ℓ.nthreads - t / 128 * 128) :=
    List.filter_congr fun k _ => by simp only [decide_eq_decide]; omega
  have h32 : ((List.range 32).filter fun k => decide (t / 32 * 32 + k < ℓ.nthreads)) =
      (List.range 32).filter fun k => decide (k < ℓ.nthreads - t / 32 * 32) :=
    List.filter_congr fun k _ => by simp only [decide_eq_decide]; omega
  simp only [Env.lanes, wgThreads, bits, env, threadEnv, h128, h32, range_filter_lt, sum_two_pow]
  refine Nat.eq_of_testBit_eq fun i => ?_
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, Nat.testBit_two_pow_sub_one]
  by_cases hi : i < 32
  · simp only [hi, decide_true, Bool.true_and, decide_eq_decide]; omega
  · simp only [hi, decide_false, Bool.false_and, false_eq_decide_iff]; omega

/-- In a warp the launch holds whole, the full mask elects the lane the launch chooses. -/
theorem KLaunch.env_elected (ℓ : KLaunch) (d : KDecoded) (c : Nat) {t : Nat} (h : t / 32 * 32 + 32 ≤ ℓ.nthreads) :
    (ℓ.env d c t).elected full = some (Fin.ofNat 32 (ℓ.leader c (t / 32) full)) := by
  have hl : (ℓ.env d c t).lanes = full := by
    rw [env_lanes, List.filter_eq_self.2 fun k hk => decide_eq_true (by have := List.mem_range.1 hk; omega)]; decide
  have hf : ((List.finRange 32).filter fun k => full.testBit k.val && full.testBit k.val) = List.finRange 32 := by decide
  simp only [Env.elected, Env.peers, Env.mates, hl, hf, List.length_finRange]
  rw [List.getElem?_eq_getElem (by simpa using Nat.mod_lt _ (by decide)), List.getElem_finRange]
  rfl

/-- `throw` in `Except`, its error. -/
theorem throw_eq_error {α : Type} (m : String) : (throw m : Except String α) = .error m := rfl

/-! ## Clusters

A launch's clusters (`Front.Clusters`) tiling its grid: `cta` is `rank`'s inverse, so a cluster holds one CTA of each
rank and no other. -/

/-- An index read back from its coordinates (`pos`, `linearIndex`). -/
theorem linearIndex_pos (e : Nat × Nat × Nat) (i : Nat) : linearIndex e (pos e i) = i := by
  obtain ⟨a, b, c⟩ := e
  simp only [linearIndex, pos]
  rw [← Nat.div_div_eq_div_mul, Nat.mod_add_div (i / a) b, Nat.mod_add_div]

/-- Coordinates within an extent read back from their index. -/
theorem pos_linearIndex {e p : Nat × Nat × Nat} (h1 : p.1 < e.1) (h2 : p.2.1 < e.2.1) :
    pos e (linearIndex e p) = p := by
  obtain ⟨a, b, c⟩ := e
  obtain ⟨x, y, z⟩ := p
  simp only at h1 h2
  have ha : 0 < a := by omega
  have hb : 0 < b := by omega
  simp only [linearIndex, pos, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_⟩
  · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h1]
  · rw [Nat.add_mul_div_left _ _ ha, Nat.div_eq_of_lt h1, Nat.zero_add, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt h2]
  · rw [← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ ha, Nat.div_eq_of_lt h1, Nat.zero_add,
      Nat.add_mul_div_left _ _ hb, Nat.div_eq_of_lt h2, Nat.zero_add]

/-- Coordinates within an extent have an index below its size. -/
theorem linearIndex_lt {e p : Nat × Nat × Nat} (h1 : p.1 < e.1) (h2 : p.2.1 < e.2.1) (h3 : p.2.2 < e.2.2) :
    linearIndex e p < PTX.vol e := by
  obtain ⟨a, b, c⟩ := e
  obtain ⟨x, y, z⟩ := p
  simp only at h1 h2 h3
  simp only [linearIndex, PTX.vol]
  have h4 : y + b * z + 1 ≤ b * c := by nlinarith
  nlinarith

/-- A coordinate's block corner plus an offset within the block stays below an extent the block divides. -/
theorem corner_lt {x g e a : Nat} (hx : x < g) (hd : g % e = 0) (ha : a < e) : x - x % e + a < g := by
  have he : 0 < e := by omega
  have h1 : x - x % e = e * (x / e) := by have := Nat.mod_add_div x e; omega
  obtain ⟨m, rfl⟩ := Nat.dvd_of_mod_eq_zero hd
  have : x / e < m := (Nat.div_lt_iff_lt_mul he).mpr (by rw [Nat.mul_comm]; exact hx)
  rw [h1]
  nlinarith

theorem corner_mod {x e a : Nat} (ha : a < e) : (x - x % e + a) % e = a := by
  have h1 : x - x % e = e * (x / e) := by have := Nat.mod_add_div x e; omega
  rw [h1, Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]

theorem corner_corner {x e a : Nat} (ha : a < e) : (x - x % e + a) - (x - x % e + a) % e = x - x % e := by
  rw [corner_mod ha]; omega

/-- Clusters tiling their grid: each shape component positive and dividing the grid's (`PTX.Launchable`). -/
def Clusters.Tiles (K : Clusters) : Prop :=
  0 < K.shape.1 ∧ 0 < K.shape.2.1 ∧ 0 < K.shape.2.2 ∧
    K.grid.1 % K.shape.1 = 0 ∧ K.grid.2.1 % K.shape.2.1 = 0 ∧ K.grid.2.2 % K.shape.2.2 = 0

theorem pos_lt {e : Nat × Nat × Nat} {i : Nat} (h : i < PTX.vol e) :
    (pos e i).1 < e.1 ∧ (pos e i).2.1 < e.2.1 ∧ (pos e i).2.2 < e.2.2 := by
  obtain ⟨a, b, c⟩ := e
  simp only [PTX.vol] at h
  have ha : 0 < a := by rcases Nat.eq_zero_or_pos a with rfl | h' <;> simp_all
  have hb : 0 < b := by rcases Nat.eq_zero_or_pos b with rfl | h' <;> simp_all
  simp only [pos]
  refine ⟨Nat.mod_lt _ ha, Nat.mod_lt _ hb, ?_⟩
  rw [Nat.div_lt_iff_lt_mul (Nat.mul_pos ha hb)]; rw [Nat.mul_assoc] at h; linarith [Nat.mul_comm (a * b) c,
    show a * (b * c) = c * (a * b) by ring]

/-- A coordinate's block corner: the quotient times the extent is the coordinate less the remainder. -/
theorem div_mul_corner (x e : Nat) : x / e * e = x - x % e := by
  rw [Nat.mul_comm]
  exact (Nat.sub_eq_of_eq_add (by rw [Nat.add_comm]; exact (Nat.mod_add_div x e).symm)).symm

/-- The CTA of rank `r` in CTA `c`'s cluster, by its coordinates' block corners. -/
theorem Clusters.cta_corner (K : Clusters) (c r : Nat) : K.cta c r =
    linearIndex K.grid ((pos K.grid c).1 - (pos K.grid c).1 % K.shape.1 + (pos K.shape r).1,
      (pos K.grid c).2.1 - (pos K.grid c).2.1 % K.shape.2.1 + (pos K.shape r).2.1,
      (pos K.grid c).2.2 - (pos K.grid c).2.2 % K.shape.2.2 + (pos K.shape r).2.2) := by
  simp only [Clusters.cta, Clusters.id, div_mul_corner]

/-- A CTA's cluster's name, its first CTA: its coordinates' block corners. -/
theorem Clusters.clu_corner (K : Clusters) (c : Nat) : K.clu c =
    linearIndex K.grid ((pos K.grid c).1 - (pos K.grid c).1 % K.shape.1,
      (pos K.grid c).2.1 - (pos K.grid c).2.1 % K.shape.2.1, (pos K.grid c).2.2 - (pos K.grid c).2.2 % K.shape.2.2) := by
  simp [Clusters.clu, Clusters.cta_corner, pos]

/-- The CTA of rank `r` (below the cluster's size) of a CTA's cluster is in the grid, of rank `r`, in that cluster. -/
theorem Clusters.cta_spec {K : Clusters} (hK : K.Tiles) {c r : Nat} (hc : c < PTX.vol K.grid)
    (hr : r < PTX.vol K.shape) :
    K.cta c r < PTX.vol K.grid ∧ K.rank (K.cta c r) = r ∧ K.clu (K.cta c r) = K.clu c := by
  obtain ⟨⟨gx, gy, gz⟩, ⟨ex, ey, ez⟩⟩ := K
  obtain ⟨hex, hey, hez, hdx, hdy, hdz⟩ := hK
  simp only at hex hey hez hdx hdy hdz
  obtain ⟨px, py, pz⟩ := pos_lt hc
  obtain ⟨qx, qy, qz⟩ := pos_lt hr
  set x := (pos (gx, gy, gz) c).1
  set y := (pos (gx, gy, gz) c).2.1
  set z := (pos (gx, gy, gz) c).2.2
  set a := (pos (ex, ey, ez) r).1
  set b := (pos (ex, ey, ez) r).2.1
  set d := (pos (ex, ey, ez) r).2.2
  have hcx := corner_lt px hdx qx
  have hcy := corner_lt py hdy qy
  have hcz := corner_lt pz hdz qz
  have hcta : Clusters.cta ⟨(gx, gy, gz), (ex, ey, ez)⟩ c r =
      linearIndex (gx, gy, gz) (x - x % ex + a, y - y % ey + b, z - z % ez + d) := Clusters.cta_corner _ c r
  have hp : pos (gx, gy, gz) (Clusters.cta ⟨(gx, gy, gz), (ex, ey, ez)⟩ c r) =
      (x - x % ex + a, y - y % ey + b, z - z % ez + d) := by rw [hcta]; exact pos_linearIndex hcx hcy
  refine ⟨?_, ?_, ?_⟩
  · rw [hcta]; exact linearIndex_lt hcx hcy hcz
  · simp only [Clusters.rank, Clusters.place, hp, corner_mod qx, corner_mod qy, corner_mod qz]
    exact linearIndex_pos _ r
  · rw [Clusters.clu_corner, Clusters.clu_corner, hp]
    simp only [corner_corner qx, corner_corner qy, corner_corner qz]
    rfl

/-- A CTA in the grid, in the cluster of CTA `c`, is the CTA of its rank there. -/
theorem Clusters.cta_rank {K : Clusters} (hK : K.Tiles) {c c' : Nat} (hc : c < PTX.vol K.grid)
    (hc' : c' < PTX.vol K.grid) (h : K.clu c' = K.clu c) : K.cta c (K.rank c') = c' := by
  obtain ⟨⟨gx, gy, gz⟩, ⟨ex, ey, ez⟩⟩ := K
  obtain ⟨hex, hey, hez, hdx, hdy, hdz⟩ := hK
  simp only at hex hey hez hdx hdy hdz
  obtain ⟨px, py, pz⟩ := pos_lt hc
  obtain ⟨px', py', pz'⟩ := pos_lt hc'
  simp only at px py pz px' py' pz'
  rw [Clusters.clu_corner, Clusters.clu_corner] at h
  have h' := congrArg (pos (gx, gy, gz)) h
  rw [pos_linearIndex (by simp only; omega) (by simp only; omega),
    pos_linearIndex (by simp only; omega) (by simp only; omega)] at h'
  simp only [Prod.mk.injEq] at h'
  obtain ⟨hx, hy, hz⟩ := h'
  have hpr : pos (ex, ey, ez) (Clusters.rank ⟨(gx, gy, gz), (ex, ey, ez)⟩ c') =
      ((pos (gx, gy, gz) c').1 % ex, (pos (gx, gy, gz) c').2.1 % ey, (pos (gx, gy, gz) c').2.2 % ez) :=
    pos_linearIndex (Nat.mod_lt _ hex) (Nat.mod_lt _ hey)
  simp only [Clusters.cta_corner, hpr]
  rw [← hx, ← hy, ← hz]
  rw [Nat.sub_add_cancel (Nat.mod_le _ _), Nat.sub_add_cancel (Nat.mod_le _ _), Nat.sub_add_cancel (Nat.mod_le _ _)]
  exact linearIndex_pos _ c'

/-- A CTA's rank is below its cluster's size. -/
theorem Clusters.rank_lt {K : Clusters} (hK : K.Tiles) (c : Nat) : K.rank c < PTX.vol K.shape := by
  obtain ⟨hex, hey, hez, -⟩ := hK
  exact linearIndex_lt (Nat.mod_lt _ hex) (Nat.mod_lt _ hey) (Nat.mod_lt _ hez)

/-- **A cluster holds `vol shape` CTAs**: of a grid's CTAs, those in CTA `c`'s cluster are as many as its ranks. -/
theorem Clusters.card {K : Clusters} (hK : K.Tiles) (c : Fin (PTX.vol K.grid)) :
    ((Finset.univ : Finset (Fin (PTX.vol K.grid))).filter fun c' : Fin (PTX.vol K.grid) => K.clu c' = K.clu c).card =
      PTX.vol K.shape := by
  rw [← Finset.card_map ⟨Fin.val, Fin.val_injective⟩, ← Finset.card_range (PTX.vol K.shape)]
  apply Finset.card_nbij' K.rank (K.cta c)
  · intro a ha
    simp only [Finset.coe_map, Function.Embedding.coeFn_mk, Set.mem_image, Finset.mem_coe, Finset.mem_filter,
      Finset.mem_univ, true_and] at ha
    obtain ⟨c', -, rfl⟩ := ha
    exact Finset.mem_coe.2 (Finset.mem_range.2 (K.rank_lt hK c'))
  · intro r hr
    have hr' := Finset.mem_range.1 (Finset.mem_coe.1 hr)
    obtain ⟨h1, -, h3⟩ := K.cta_spec hK c.isLt hr'
    simp only [Finset.coe_map, Function.Embedding.coeFn_mk, Set.mem_image, Finset.mem_coe, Finset.mem_filter,
      Finset.mem_univ, true_and]
    exact ⟨⟨_, h1⟩, h3, rfl⟩
  · intro a ha
    simp only [Finset.coe_map, Function.Embedding.coeFn_mk, Set.mem_image, Finset.mem_coe, Finset.mem_filter,
      Finset.mem_univ, true_and] at ha
    obtain ⟨c', hc', rfl⟩ := ha
    exact K.cta_rank hK c.isLt c'.isLt hc'
  · intro r hr
    exact (K.cta_spec hK c.isLt (Finset.mem_range.1 (Finset.mem_coe.1 hr))).2.1

/-- In clusters of one CTA, each CTA has rank 0. -/
@[simp] theorem Clusters.rank_one (g : Nat × Nat × Nat) (c : Nat) : (⟨g, (1, 1, 1)⟩ : Clusters).rank c = 0 := by
  simp only [Clusters.rank, Clusters.place, Nat.mod_one, linearIndex]

/-- In clusters of one CTA, each CTA is its cluster's first. -/
@[simp] theorem Clusters.cta_one (g : Nat × Nat × Nat) (c : Nat) : (⟨g, (1, 1, 1)⟩ : Clusters).cta c 0 = c := by
  have h := linearIndex_pos g c
  simp only [Clusters.cta_corner, Nat.mod_one, Nat.sub_zero, Nat.add_zero, pos, Nat.zero_div, Nat.zero_mod] at h ⊢
  exact h

/-- A thread's allocators are one word, its CTA's or its pair's. -/
theorem KLaunch.env_alloc {ℓ : KLaunch} {d : KDecoded} {c t : Nat} {l : Loc} (h : (ℓ.env d c t).alloc = some l) :
    ∃ u n, l = .alloc u n := by
  obtain rfl := Option.some.inj h
  split <;> exact ⟨_, _, rfl⟩

/-- CTA 0 has rank 0. -/
@[simp] theorem Clusters.rank_zero (K : Clusters) : K.rank 0 = 0 := by
  simp [Clusters.rank, Clusters.place, pos]

/-- **A launch the contract admits is tiled by its clusters**: the shape `KLaunch.cluster`, at least one CTA in each
dimension, dividing the grid's. -/
theorem KLaunch.Admits.tiles {ℓ : KLaunch} {d : KDecoded} (h : ℓ.Admits d) : ℓ.clusters.Tiles := by
  obtain ⟨hg, -, ⟨hx, hy, hz⟩, -⟩ := h.launchable
  obtain ⟨gx, gy, gz⟩ := pos_lt hg
  exact ⟨Nat.pos_of_dvd_of_pos hx (Nat.zero_lt_of_lt gx), Nat.pos_of_dvd_of_pos hy (Nat.zero_lt_of_lt gy),
    Nat.pos_of_dvd_of_pos hz (Nat.zero_lt_of_lt gz), Nat.mod_eq_zero_of_dvd hx, Nat.mod_eq_zero_of_dvd hy,
    Nat.mod_eq_zero_of_dvd hz⟩

theorem KLaunch.Admits.x_pos {ℓ : KLaunch} {d : KDecoded} (h : ℓ.Admits d) :
    0 < ℓ.grid.1 ∧ 0 < ℓ.block.1 :=
  ⟨Nat.zero_lt_of_lt (pos_lt h.launchable.1).1, Nat.zero_lt_of_lt (pos_lt h.launchable.2.1).1⟩

/-- **A kernel that pairs CTAs is launched in clusters of an even number of CTAs** (S:41076–41077). -/
theorem KLaunch.Admits.even {ℓ : KLaunch} {d : KDecoded} (h : ℓ.Admits d) (hp : d.peers = true) :
    Even (PTX.vol ℓ.cluster) :=
  even_iff_two_dvd.mpr (h.launchable.2.2.2.2.1 hp)

/-- **A launch of one CTA a cluster of an unpaired kernel** meets `KLaunch.Admits`' `launchable` once PTX allows its
grid and block at that shape. -/
theorem KLaunch.single {ℓ : KLaunch} {d : KDecoded} (hℓ : ℓ.cluster = (1, 1, 1)) (hp : d.peers = false)
    (h : PTX.Launchable d.dirs false ℓ.grid ℓ.block (1, 1, 1)) :
    PTX.Launchable d.dirs d.peers ℓ.grid ℓ.block ℓ.cluster := by
  rw [hℓ, hp]
  exact h

/-- Adjacent ranks in a pair belong to distinct CTAs. -/
theorem Clusters.peer_ne {K : Clusters} (hK : K.Tiles) {c : Nat} (hc : c < PTX.vol K.grid) :
    peerCta K c ≠ some c := by
  unfold peerCta
  split
  · rename_i hr
    intro he
    have eq := (K.cta_spec hK hc hr).2.1.symm.trans (congrArg K.rank (Option.some.inj he))
    have diff := congrArg (fun n => K.rank c ^^^ n) eq
    simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor, Nat.one_ne_zero] at diff
  · simp

/-- **A kernel launch's program meets the launch premise** (`Prog.Launch`), whatever its shape, where its clusters tile
the grid (`KLaunch.Admits.tiles`): thread `i` of CTA `c` has 32 for each of the `⌈n / 32⌉` warps its CTA's `n` threads
fill; its cluster's `KLaunch.cluster` CTAs' threads; and the threads `k` with `⌊i / 128⌋·128 + k` below the block's
threads, those of its warpgroup. -/
theorem KLaunch.prog_launch_of_tiles (ℓ : KLaunch) (d : KDecoded)
    (hK : ℓ.clusters.Tiles) : (ℓ.prog d).Launch := by
  rintro ⟨c, i⟩
  have hi := i.isLt
  refine ⟨?_, ?_, fun k => ?_⟩
  · have himg : ((Finset.univ.filter fun t' : Fin ℓ.nctas × Fin ℓ.nthreads => (t'.1 : Nat) = c).image
        fun t' => t'.2.val / 32) = Finset.range ((ℓ.nthreads + 31) / 32) := by
      ext q
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
      constructor
      · rintro ⟨⟨c', i'⟩, -, rfl⟩
        have := i'.isLt
        omega
      · intro hq
        exact ⟨(c, ⟨32 * q, by omega⟩), rfl, by simp⟩
    have hc := congrArg Finset.card himg
    rw [Finset.card_range] at hc
    exact (congrArg (32 * ·) hc).symm
  · have hclu : (Finset.univ.filter fun t' : Fin ℓ.nctas × Fin ℓ.nthreads =>
        (ℓ.prog d).clu ((ℓ.prog d).cta t') = (ℓ.prog d).clu ((ℓ.prog d).cta (c, i))) =
        ((Finset.univ : Finset (Fin ℓ.nctas)).filter fun c' : Fin ℓ.nctas =>
          (ℓ.clusters).clu c' = (ℓ.clusters).clu c) ×ˢ Finset.univ := by
      ext ⟨c', i'⟩
      rw [Finset.mem_filter, Finset.mem_product]
      simp only [Finset.mem_univ, true_and, and_true, Finset.mem_filter, prog]
    have hcard : ((Finset.univ : Finset (Fin ℓ.nctas)).filter fun c' : Fin ℓ.nctas =>
        ℓ.clusters.clu c' = ℓ.clusters.clu c).card = PTX.vol ℓ.cluster := Clusters.card (K := ℓ.clusters) hK c
    rw [hclu, Finset.card_product, hcard, Finset.card_univ, Fintype.card_fin]
    rfl
  · have hf : ((List.range 128).filter fun k => decide (i.val / 128 * 128 + k < ℓ.nthreads)) =
        (List.range 128).filter fun k => decide (k < ℓ.nthreads - i.val / 128 * 128) :=
      List.filter_congr fun k _ => by simp only [decide_eq_decide]; omega
    simp only [prog, wgThreads, env, threadEnv, hf, range_filter_lt, sum_two_pow, Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
    constructor
    · intro hk
      exact ⟨(c, ⟨i.val / 128 * 128 + k.val, by omega⟩), rfl, by simp; omega, by simp⟩
    · rintro ⟨⟨c', i'⟩, -, h1, h2⟩
      have := i'.isLt
      simp only at h1 h2
      omega

/-- An admitted launch tiles its grid. -/
theorem KLaunch.prog_launch (ℓ : KLaunch) (d : KDecoded) (h : ℓ.Admits d) : (ℓ.prog d).Launch :=
  ℓ.prog_launch_of_tiles d h.tiles

end Lachesis.Front

#print axioms Lachesis.Front.KLaunch.prog_launch
