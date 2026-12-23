import Proofs.Snapshot.Sampling.Lockstep.Equation

/-!
# What memory holds after a barrier

`touches` is what a line accesses, from the numbers of its operands: `Acc` of a step's record exactly (`acc_iff`). So the
accesses of a phase are those of the lines executed since the last barrier (`Sweep.logged`), and a barrier leaves a store's
value where it wrote (`Sweep.stores`), an atomic's fold where threads updated (`Sweep.folded`), and every other byte as it
was (`Sweep.still`), which a load reads (`Sweep.ld_shared`).
-/

namespace Lachesis.Lockstep
open Front hiding Line
open Project Flow Warp

/-! ## The accesses of a line -/

variable {ℓ : KLaunch} {d : KDecoded} {T : Table d} {c : Fin ℓ.nctas} {b e p q : Nat} {u : Fin ℓ.nthreads}

/-- **The accesses of an executed line** are those its operands name. -/
theorem acc_iff (F : Flat T ℓ) {t : Nat} {s z : State} {r : StepOut Loc} {i : Instr Nat} (ok : lineOk i = true)
    (h : Took (ℓ.env d c t) s i r z) (fp : List Loc) (k : Kind) : Acc r fp k ↔ touches (ℓ.env d c t) (read s) i fp k :=
  acc_val (fun _ _ => F.val) ok h fp k

/-- What a thread at a line accesses: what its operands name, where the guard lets it. -/
theorem acc_on (F : Flat T ℓ) {C : Cfg ℓ.nthreads} (on : (C.st u).pc = p) {g : Guard Nat} {i : Instr Nat}
    (line : T.line p = some (g, i)) {r : StepOut Loc} {z : State} (v : Valid (ℓ.env d c u) (C.st u) r z) (fp : List Loc) (k : Kind) :
    Acc r fp k ↔ Act C u g ∧ touches (ℓ.env d c u) (read (C.st u)) i fp k := by
  rcases acts on line v with ⟨act, h⟩ | ⟨act, rfl, -⟩
  · rw [acc_iff F (Table.lineOk_of line) h, and_iff_right act]
  · simp [acc_empty, act]

theorem mem_cells {k n : Nat} {l : Loc} : l ∈ cells c T k n ↔ ∃ j < k, l = cell c T (n + j) := by
  simp [cells, cell, eq_comm]

theorem cell_mem {k n j : Nat} : cell c T j ∈ cells c T k n ↔ n ≤ j ∧ j < n + k := by
  rw [mem_cells]
  simp only [cell, Loc.byte.injEq, true_and]
  exact ⟨fun ⟨i, _, _⟩ => by omega, fun h => ⟨j - n, by omega, by omega⟩⟩

theorem cells_length {k n : Nat} : (cells c T k n).length = k := by simp [cells]

theorem cells_nodup {k n : Nat} : (cells c T k n).Nodup :=
  (List.nodup_range).map fun i j h => by simpa [cell] using h

/-- Memory holds one number at given bytes. -/
theorem Holds.unique {mem : Loc → Val} {fp : List Loc} {a b : Nat} (ha : Holds mem fp a) (hb : Holds mem fp b) : a = b := by
  refine Nat.eq_of_testBit_eq fun i => ?_
  by_cases lt : i < 8 * fp.length
  · have in' : i / 8 < fp.length := by omega
    have at_ := List.getElem?_eq_getElem in'
    have := (ha.2 _ _ at_).symm.trans (hb.2 _ _ at_)
    have := congrArg (·.testBit (i % 8)) (Val.num.inj this)
    simp only [bits, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, show i % 8 < 8 by omega, decide_true, Bool.true_and,
      show i % 8 + 8 * (i / 8) = i by omega] at this
    exact this
  have hi : 2 ^ (8 * fp.length) ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
  rw [Nat.testBit_lt_two_pow (ha.1.trans_le hi), Nat.testBit_lt_two_pow (hb.1.trans_le hi)]

/-- What an instruction accesses: whether it writes, in which window, the bytes of an element, how many of them, from which
address. -/
def access : Instr Nat → Option (Bool × Win × Nat × Nat × Src Nat)
  | .ld _ w k xs a => some (false, w, k, xs.length, a)
  | .st _ w k a xs => some (true, w, k, xs.length, a)
  | .atom _ w k _ _ a _ => some (true, w, k, 1, a)
  | _ => none

theorem access_stores {i : Instr Nat} {wr : Bool} {w : Win} {k m : Nat} {a : Src Nat} (h : access i = some (wr, w, k, m, a)) :
    stores i = wr := by cases i <;> cases h <;> rfl

theorem access_ok {i : Instr Nat} (ok : lineOk i = true) {wr : Bool} {w : Win} {k m : Nat} {a : Src Nat}
    (h : access i = some (wr, w, k, m, a)) : winOk w = true ∧ (wr = true → w ≠ .sp .param) := by
  cases i <;> cases h <;> simp only [lineOk] at ok <;> split at ok <;> simp_all

/-- An access is of an element there, and the instruction writes unless it is a read. -/
theorem touches_access {env : Env Nat Loc} {s : State} {i : Instr Nat} {fp : List Loc} {kd : Kind} (h : touches env (read s) i fp kd) :
    ∃ wr w k m a fps, access i = some (wr, w, k, m, a) ∧ env.elems w k m (read s a) = some fps ∧ fp ∈ fps ∧ (kd ≠ .read → wr = true) := by
  cases i <;> simp only [touches] at h
  case ld => obtain ⟨rfl, fps, hf, m⟩ := h; exact ⟨_, _, _, _, _, fps, rfl, hf, m, fun h => absurd rfl h⟩
  case st => obtain ⟨fps, hf, i, x, at_, -⟩ := h; exact ⟨_, _, _, _, _, fps, rfl, hf, List.mem_of_getElem? at_, fun _ => rfl⟩
  case atom => exact ⟨_, _, _, _, _, [fp], rfl, by rw [Env.elems_one, h.1]; rfl, List.mem_singleton_self _, fun _ => rfl⟩

/-- An instruction writes byte `l`, its operands' numbers given by `v`. -/
def wrote (env : Env Nat Loc) (v : Src Nat → Nat) (i : Instr Nat) (l : Loc) : Prop :=
  ∃ w k m a fps, access i = some (true, w, k, m, a) ∧ env.elems w k m (v a) = some fps ∧ ∃ fp ∈ fps, l ∈ fp

theorem wrote_stores {env : Env Nat Loc} {v : Src Nat → Nat} {i : Instr Nat} {l : Loc} (h : wrote env v i l) : stores i = true :=
  let ⟨_, _, _, _, _, ac, _⟩ := h; access_stores ac

/-- How an instruction accesses the array: whether it writes, from which address, how many bytes. -/
def Phase.reaches (i : Instr Nat) : Option (Bool × Src Nat × Nat) := match access i with
  | some (wr, .sp .shared, k, m, a) => some (wr, a, k * m)
  | _ => none

theorem Phase.reaches_stores {i : Instr Nat} {wr : Bool} {a : Src Nat} {n : Nat} (h : Phase.reaches i = some (wr, a, n)) : stores i = wr := by
  unfold Phase.reaches at h
  split at h <;> cases h
  exact access_stores ‹_›

/-- The first address and the size of the shared memory an instruction writes, its operands' numbers given by `v`. -/
def span (v : Src Nat → Nat) (i : Instr Nat) : Option (Nat × Nat) := match Phase.reaches i with
  | some (true, a, n) => some (v a, n)
  | _ => none

theorem at_locate {t k m a : Nat} {w : Win} {fps : List (List Loc)} (h : (ℓ.env d c t).elems w k m a = some fps) {fp : List Loc}
    (hf : fp ∈ fps) {l : Loc} (hl : l ∈ fp) : ∃ n, (ℓ.env d c t).locate w 1 n = some l := by
  simp only [Env.elems, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨-, -, h⟩ := h
  obtain ⟨_, -, h⟩ := mem_mapM h hf
  obtain ⟨_, -, h⟩ := mem_mapM h hl
  exact ⟨_, h⟩

/-- The bytes of element `i` are among those of the access. -/
theorem elem_mem {k m n i : Nat} {l : Loc} (hi : i < m) (h : l ∈ cells c T k (n + i * k)) : l ∈ cells c T (k * m) n := by
  obtain ⟨j, hj, rfl⟩ := mem_cells.mp h
  have : (i + 1) * k ≤ k * m := by rw [Nat.mul_comm k]; exact Nat.mul_le_mul_right _ hi
  rw [Nat.succ_mul] at this
  exact cell_mem.mpr ⟨by omega, by omega⟩

/-- A byte of the array that an access names is its CTA's, and the access is of the array, from its address on. -/
theorem cell_in (F : Flat T ℓ) {c' : Fin ℓ.nctas} {t k m a j : Nat} {w : Win} (ok : winOk w = true) {fps : List (List Loc)}
    (h : (ℓ.env d c t).elems w k m a = some fps) {fp : List Loc} (hf : fp ∈ fps) (hj : cell c' T j ∈ fp) :
    c' = c ∧ w = .sp .shared ∧ a ≤ T.base + j ∧ T.base + j < a + k * m := by
  by_cases sh : w = .sp .shared
  swap
  · obtain ⟨_, h⟩ := at_locate h hf hj
    have := (near_locate ok h).1
    rw [ite_eq_right sh] at this
    simp [cell, Loc.ByteAt] at this
  subst sh
  obtain ⟨lo, rfl⟩ := F.elems h
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hf
  have hm := elem_mem (List.mem_range.mp hi) hj
  obtain ⟨_, -, eq⟩ := mem_cells.mp hm
  obtain rfl : c' = c := Fin.ext (by simp [cell] at eq; exact eq.1)
  have := cell_mem.mp hm
  exact ⟨rfl, rfl, by omega, by omega⟩

/-! ## From barrier to barrier -/

/-- No access logged in the phase writes the `k` bytes of the array from `n`. -/
def Calm (C : Cfg ℓ.nthreads) (c : Fin ℓ.nctas) (T : Table d) (k n : Nat) : Prop :=
  ∀ u fp kd, C.log u fp kd → (∃ l ∈ cells c T k n, l ∈ fp) → kd = .read

/-- Thread `u` at line `m` writes none of the `k` bytes of the array from `n`. -/
def Off (C : Nat → Cfg ℓ.nthreads) (T : Table d) (k n m : Nat) (u : Fin ℓ.nthreads) : Prop :=
  match T.line m with
  | some (g, i) => Act (C m) u g → match span (arg (C m) u) i with
    | some (a, w) => a + w ≤ T.base + n ∨ T.base + n + k ≤ a
    | none => True
  | none => True

/-- The lines of `[p, q)` that write memory. -/
def Table.between (T : Table d) (p q : Nat) : List Nat := T.writers.filter fun m => Nat.ble p m && Nat.blt m q

theorem Table.between_mem {m : Nat} (h : m ∈ T.writers) (lo : p ≤ m) (hi : m < q) : m ∈ T.between p q := by
  simp [Table.between, h, lo, hi]

namespace Sweep
variable {C : Nat → Cfg ℓ.nthreads} {r : Nat → Fin ℓ.nthreads → StepOut Loc} {g : Guard Nat}

/-- What a thread accesses at a line. -/
theorem acc (S : Sweep T c b e C r) (lo : b ≤ p) (hi : p < e) (on : On C p u) {i : Instr Nat} (line : T.line p = some (g, i))
    (fp : List Loc) (k : Kind) : Acc (r p u) fp k ↔ Act (C p) u g ∧ touches (ℓ.env d c u) (read ((C p).st u)) i fp k :=
  acc_on S.flat on line (S.step lo hi on).1 fp k

/-- An access that writes some of the array's bytes is made by a line that writes memory, and not elsewhere. -/
theorem hits (S : Sweep T c b e C r) (lo : b ≤ p) (hi : p < e) (on : On C p u) {fp : List Loc} {kd : Kind} (acc : Acc (r p u) fp kd)
    (w : kd ≠ .read) {k n : Nat} {l : Loc} (h1 : l ∈ cells c T k n) (h2 : l ∈ fp) : p ∈ T.writers ∧ ¬Off C T k n p u := by
  obtain ⟨⟨g, i⟩, line, -⟩ := S.goes lo hi on
  obtain ⟨act, tc⟩ := (S.acc lo hi on line fp kd).mp acc
  obtain ⟨j, jk, rfl⟩ := mem_cells.mp h1
  obtain ⟨wr, _, _, _, _, _, ac, hf, hm, wr'⟩ := touches_access tc
  cases wr' w
  obtain ⟨-, rfl, h1, h2⟩ := cell_in S.flat (access_ok (Table.lineOk_of line) ac).1 hf hm h2
  refine ⟨Table.writers_mem line (access_stores ac), fun off => ?_⟩
  simp only [Off, line, span, Phase.reaches, ac] at off
  have : _ ∨ _ := off act
  simp only [arg] at this
  omega

/-- What each tick adds a thread's accesses to holds those of the lines executed since. -/
private theorem adds (S : Sweep T c b e C r) {A : Cfg ℓ.nthreads → Prop} (lo : b ≤ p) (pq : p ≤ q) (hi : q ≤ e) {fp : List Loc} {k : Kind}
    (tick : ∀ m, p ≤ m → m < q → Tick d c m (C m) (C (m + 1)) (r m) → (A (C (m + 1)) ↔ A (C m) ∨ On C m u ∧ Acc (r m u) fp k)) :
    A (C q) ↔ A (C p) ∨ ∃ m, p ≤ m ∧ m < q ∧ On C m u ∧ Acc (r m u) fp k := by
  have last {P : Nat → Prop} {m : Nat} (h : p ≤ m) : (∃ q, p ≤ q ∧ q < m + 1 ∧ P q) ↔ (∃ q, p ≤ q ∧ q < m ∧ P q) ∨ P m := by
    simp only [Nat.lt_succ_iff_lt_or_eq, or_and_right, and_or_left, exists_or]
    simp [h]
  exact S.along (P := fun q => A (C q) ↔ A (C p) ∨ ∃ m, p ≤ m ∧ m < q ∧ On C m u ∧ Acc (r m u) fp k) lo pq hi (by simp; omega)
    (fun m h1 h2 t ih => by rw [tick m h1 h2 t, ih, last h1, or_assoc]) fun m h1 same off ih => by rw [same, ih, last h1]; simp [off u]

/-- The accesses of the phase are the earlier ones and those of the lines executed since. -/
theorem logged (S : Sweep T c b e C r) (none' : T.open_ p q = true) (lo : b ≤ p) (pq : p ≤ q) (hi : q ≤ e)
    (u : Fin ℓ.nthreads) (fp : List Loc) (k : Kind) :
    (C q).log u fp k ↔ (C p).log u fp k ∨ ∃ m, p ≤ m ∧ m < q ∧ On C m u ∧ Acc (r m u) fp k :=
  S.adds (A := (·.log u fp k)) lo pq hi fun _ h1 h2 tick => (tick.log u fp k).trans (and_iff_right (Table.no_bar none' h1 h2))

/-- The accesses of the whole run, likewise. -/
theorem seen (S : Sweep T c b e C r) (lo : b ≤ p) (pq : p ≤ q) (hi : q ≤ e) (u : Fin ℓ.nthreads) (fp : List Loc) (k : Kind) :
    (C q).seen u fp k ↔ (C p).seen u fp k ∨ ∃ m, p ≤ m ∧ m < q ∧ On C m u ∧ Acc (r m u) fp k :=
  S.adds (A := (·.seen u fp k)) lo pq hi fun _ _ _ tick => tick.seen u fp k

/-- **The barrier**: the whole CTA is there, memory takes in the phase's writes, and a new phase begins. -/
theorem bar (S : Sweep T c b e C r) (lo : b ≤ p) (hi : p < e) (on : On C p u) (line : T.line p = some (none, .bar (.imm 0) (.imm 0) .sync)) :
    (∀ v, On C p v) ∧ Absorb (C p).log (C p).mem (C (p + 1)).mem ∧ ∀ v fp k, ¬(C (p + 1)).log v fp k := by
  have bar : BarAt d p := (T.at_ p).trans line
  have tick := S.tick p lo hi ⟨u, on⟩
  refine ⟨(S.can p lo hi ⟨u, on⟩).bar bar, by simpa [bar] using tick.mem, fun v fp k h => ((tick.log v fp k).mp h).1 bar⟩

/-- **Bytes no line writes are kept**, over any number of barriers. -/
theorem still (S : Sweep T c b e C r) (lo : b ≤ p) (pq : p ≤ q) (hi : q ≤ e) {k n : Nat} (calm : Calm (C p) c T k n)
    (off : ∀ m ∈ T.between p q, ∀ u, On C m u → Off C T k n m u) :
    Calm (C q) c T k n ∧ ∀ l ∈ cells c T k n, (C q).mem l = (C p).mem l := by
  refine S.along (P := fun q => Calm (C q) c T k n ∧ ∀ l ∈ cells c T k n, (C q).mem l = (C p).mem l) lo pq hi ⟨calm, fun _ _ => rfl⟩
    (fun m h1 h2 tick ⟨calm, same⟩ => ⟨fun u fp kd h ⟨l, hl, hm⟩ => ?_, fun l hl => ?_⟩) fun m _ same _ ih => by rw [same]; exact ih
  · obtain ⟨-, h | ⟨on, h⟩⟩ := (tick.log u fp kd).mp h
    · exact calm u fp kd h ⟨l, hl, hm⟩
    by_contra w
    obtain ⟨wr, no⟩ := S.hits (by omega) (by omega) on h w hl hm
    exact no (off m (Table.between_mem wr h1 h2) u on)
  rw [← same l hl]
  have mem := tick.mem
  split at mem
  · exact mem.kept l fun u fp kd h hm => calm u fp kd h ⟨l, hl, hm⟩
  rw [mem]

/-- A number the bytes hold, they keep. -/
theorem keeps (S : Sweep T c b e C r) (lo : b ≤ p) (pq : p ≤ q) (hi : q ≤ e) {k n v : Nat} (calm : Calm (C p) c T k n)
    (off : ∀ m ∈ T.between p q, ∀ u, On C m u → Off C T k n m u) (h : Holds (C p).mem (cells c T k n) v) : Holds (C q).mem (cells c T k n) v :=
  ⟨h.1, fun j l at_ => ((S.still lo pq hi calm off).2 l (List.mem_of_getElem? at_)).trans (h.2 j l at_)⟩

/-- **A stored number is there after the barrier.** -/
theorem stores (S : Sweep T c b e C r) (lo : b ≤ p) (on : On C p u) {sem : Strength Wr} {k B : Nat} {a : Src Nat}
    {xs : List (Src Nat)} (line : T.line p = some (g, .st sem (.sp .shared) k a xs)) (act : Act (C p) u g)
    (pB : p < B) (none' : T.open_ p B = true) (at_ : On C B u) (bar : T.line B = some (none, .bar (.imm 0) (.imm 0) .sync))
    (hi : B < e) : ∀ y ∈ xs.zipIdx,
      Holds (C (B + 1)).mem (cells c T k (arg (C p) u a - T.base + y.2 * k)) (arg (C p) u y.1 % 2 ^ (8 * k)) := by
  intro y hy
  refine ⟨by rw [cells_length]; exact Nat.mod_lt _ (by positivity), fun j l hl => ?_⟩
  refine (S.bar (by omega) hi at_ bar).2.1.wrote u (cells c T k _) _
    ((S.logged none' lo pB.le hi.le u _ _).mpr (.inr ⟨p, le_rfl, pB, on, ?_⟩)) cells_nodup j l hl
  refine (S.acc lo (by omega) on line _ _).mpr ⟨act, ?_⟩
  obtain ⟨n, h⟩ := S.runs lo (by omega) on line act
  simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨n, hn, fps, hf, -⟩ := h
  have site := List.mk_mem_zipIdx_iff_getElem?.mp hy
  have lt := (List.getElem?_eq_some_iff.mp site).1
  obtain ⟨-, rfl⟩ := S.flat.elems hf
  rw [← S.flat.val hn] at hf
  exact ⟨_, hf, y.2, y.1, by simp [lt, arg, S.flat.val hn], site, rfl⟩

/-- An atomic accesses its word alone. -/
private theorem touches_atom {env : Env Nat Loc} {s : State} {i : Instr Nat} {fp fp' : List Loc} {x : Update} {k : Nat} {kd : Kind}
    (h : touches env (read s) i fp (.atom x k)) (h' : touches env (read s) i fp' kd) : fp' = fp ∧ kd = .atom x k := by
  cases i <;> simp only [touches, reduceCtorEq, false_and, and_false, exists_false] at h h'
  obtain ⟨hf, y, hy, eq⟩ := h
  obtain ⟨hf', y', hy', rfl⟩ := h'
  cases eq
  exact ⟨Option.some.inj (hf'.symm.trans hf), by rw [Option.some.inj (hy.symm.trans hy')]⟩

/-- Thread `u` updates the `k` bytes of the array from `n` by `x` at line `m`. -/
def Updates (C : Nat → Cfg ℓ.nthreads) (c : Fin ℓ.nctas) (T : Table d) (k n m : Nat) (u : Fin ℓ.nthreads) (x : Update) : Prop :=
  On C m u ∧ ∃ g i, T.line m = some (g, i) ∧ Act (C m) u g ∧ touches (ℓ.env d c u) (read ((C m).st u)) i (cells c T k n) (.atom x k)

/-- **Bytes the phase only updates hold a fold of the updates**: whatever the updates keep, and the number before them or
any one update gives, holds of the number after the barrier. -/
theorem folded (S : Sweep T c b e C r) (lo : b ≤ p) {B k n v0 : Nat} (pB : p ≤ B) (hi : B < e) (calm : Calm (C p) c T k n)
    (none' : T.open_ p B = true) (at_ : On C B u) (bar : T.line B = some (none, .bar (.imm 0) (.imm 0) .sync))
    (only : ∀ m ∈ T.between p B, ∀ u, On C m u → Off C T k n m u ∨ ∃ x, Updates C c T k n m u x)
    (h : Holds (C p).mem (cells c T k n) v0) (pos : 0 < k) :
    ∃ v, Holds (C (B + 1)).mem (cells c T k n) v ∧ ∀ P : Nat → Prop,
      (P v0 ∨ ∃ m u x, m ∈ T.between p B ∧ Updates C c T k n m u x ∧ ∀ v, P (updated x k v)) →
      (∀ m u x, m ∈ T.between p B → Updates C c T k n m u x → ∀ v, P v → P (updated x k v)) → P v := by
  obtain ⟨-, absorb, -⟩ := S.bar (by omega) hi at_ bar
  have mem : (C B).mem = (C p).mem := S.mem none' lo pB hi.le
  rw [← mem] at h
  -- what the phase wrote there are updates of all the bytes
  have wrote : ∀ u fp kd, (C B).log u fp kd → (∃ l ∈ cells c T k n, l ∈ fp) → kd ≠ .read →
      fp = cells c T k n ∧ ∃ m x, m ∈ T.between p B ∧ Updates C c T k n m u x ∧ kd = .atom x k := by
    rintro u fp kd hl ⟨l, l1, l2⟩ w
    rcases (S.logged none' lo pB hi.le u fp kd).mp hl with hl | ⟨m, m1, m2, on, acc⟩
    · exact absurd (calm u fp kd hl ⟨l, l1, l2⟩) w
    obtain ⟨wr, off⟩ := S.hits (by omega) (by omega) on acc w l1 l2
    have here := Table.between_mem wr m1 m2
    obtain ⟨x, up⟩ := (only m here u on).resolve_left off
    obtain ⟨-, g, i, line, -, tc⟩ := id up
    obtain ⟨rfl, rfl⟩ := touches_atom tc ((S.acc (by omega) (by omega) on line fp kd).mp acc).2
    exact ⟨rfl, m, x, here, up, rfl⟩
  have some' : ∀ m u x, m ∈ T.between p B → Updates C c T k n m u x → (C B).log u (cells c T k n) (.atom x k) := by
    rintro m u x hm ⟨on, g, i, line, act, tc⟩
    simp only [Table.between, List.mem_filter, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hm
    exact (S.logged none' lo pB hi.le u _ _).mpr (.inr ⟨m, hm.2.1, hm.2.2, on, (S.acc (by omega) (by omega) on line _ _).mpr ⟨act, tc⟩⟩)
  by_cases any : ∃ u x k', (C B).log u (cells c T k n) (.atom x k')
  · obtain ⟨v, hv, all⟩ := absorb.updated _ any cells_nodup (fun no => by simpa [no] using (cell_mem (c := c) (T := T) (k := k) (n := n) (j := n)).mpr ⟨le_rfl, by omega⟩) v0 h
    have whose : ∀ u x k', (C B).log u (cells c T k n) (.atom x k') →
        k' = k ∧ ∃ m, m ∈ T.between p B ∧ Updates C c T k n m u x := by
      intro u x k' hl
      have m0 : cell c T n ∈ cells c T k n := cell_mem.mpr ⟨le_rfl, by omega⟩
      obtain ⟨-, m, x', hm, up, eq⟩ := wrote u _ _ hl ⟨_, m0, m0⟩ (by simp)
      cases eq
      exact ⟨rfl, m, hm, up⟩
    refine ⟨v, hv, fun P start keep => all P ?_ ?_⟩
    · exact start.imp id fun ⟨m, u, x, hm, up, h⟩ => ⟨u, x, k, some' m u x hm up, h⟩
    intro u x k' hl v pv
    obtain ⟨rfl, m, hm, up⟩ := whose u x k' hl
    exact keep m u x hm up v pv
  refine ⟨v0, ⟨h.1, fun j l at_ => ?_⟩, fun P start _ => start.elim id fun ⟨m, u, x, hm, up, _⟩ =>
    absurd ⟨u, x, k, some' m u x hm up⟩ any⟩
  rw [absorb.kept l fun u fp kd hl m => ?_]
  · exact h.2 j l at_
  by_contra w
  obtain ⟨rfl, _, x, _, _, rfl⟩ := wrote u fp kd hl ⟨l, List.mem_of_getElem? at_, m⟩ w
  exact any ⟨u, x, k, hl⟩

end Sweep

/-! ## The least of the numbers threads offer, as signed 32-bit numbers -/

theorem updated_min (a v : Nat) : updated (.alu (.min 32 true), [a]) 4 v =
    if toInt 32 a < toInt 32 v then a % 2 ^ 32 else v % 2 ^ 32 := by
  have h : ∀ v, toInt 32 (v % 2 ^ 32) = toInt 32 v := fun v => by simp [toInt]
  simp only [updated, AtomOp.apply, AluOp.apply, Cmp.on, Cmp.test, ite_true, Nat.reduceMul, h, decide_eq_true_eq, Nat.mod_mod]
  split <;> simp

/-- The signed minima lines `p` to `B - 1` take into the word at address `a` of the array, each with its guard and operand;
`none` if one of them writes memory otherwise. -/
def Table.leasts (T : Table d) (p B a : Nat) : Option (List (Nat × Guard Nat × Src Nat)) :=
  (T.between p B).mapM fun m => match T.line m with
    | some (g, .atom _ (.sp .shared) 4 (.alu (.min 32 true)) _ (.shared a') [x]) => if Nat.beq a' a then some (m, g, x) else none
    | _ => none

/-- **A word the phase only takes signed minima into** holds the least of the number before and those offered. -/
theorem Sweep.leasts {C : Nat → Cfg ℓ.nthreads} {r : Nat → Fin ℓ.nthreads → StepOut Loc}
    (S : Sweep T c b e C r) (lo : b ≤ p) {B a : Nat} (pB : p ≤ B) (hi : B < e) (above : T.base ≤ a)
    (calm : Calm (C p) c T 4 (a - T.base))
    (none' : T.open_ p B = true) (at_ : On C B u) (bar : T.line B = some (none, .bar (.imm 0) (.imm 0) .sync))
    {M : List (Nat × Guard Nat × Src Nat)} (list : T.leasts p B a = some M)
    {v0 : Nat} (h : Holds (C p).mem (cells c T 4 (a - T.base)) v0) :
    ∃ v, Holds (C (B + 1)).mem (cells c T 4 (a - T.base)) v ∧ toInt 32 v ≤ toInt 32 v0 ∧
      (∀ y ∈ M, ∀ u, On C y.1 u → Act (C y.1) u y.2.1 → toInt 32 v ≤ toInt 32 (arg (C y.1) u y.2.2)) ∧
      (v = v0 ∨ ∃ y ∈ M, ∃ u, On C y.1 u ∧ Act (C y.1) u y.2.1 ∧ v = arg (C y.1) u y.2.2 % 2 ^ 32) := by
  have wrap : ∀ v, toInt 32 (v % 2 ^ 32) = toInt 32 v := fun v => by simp [toInt]
  -- the entry of a line, and the line of an entry
  have entry : ∀ {m y}, (match T.line m with
      | some (g, .atom _ (.sp .shared) 4 (.alu (.min 32 true)) _ (.shared a') [x]) => if Nat.beq a' a then some (m, g, x) else none
      | _ => none) = some y → y.1 = m ∧ ∃ s z, T.line m = some (y.2.1, .atom s (.sp .shared) 4 (.alu (.min 32 true)) z (.shared a) [y.2.2]) := by
    intro m y h
    split at h
    · split at h <;> cases h
      obtain rfl := Nat.beq_eq.mp ‹_›
      exact ⟨rfl, _, _, ‹_›⟩
    cases h
  have back : ∀ y ∈ M, y.1 ∈ T.between p B ∧
      ∃ s z, T.line y.1 = some (y.2.1, .atom s (.sp .shared) 4 (.alu (.min 32 true)) z (.shared a) [y.2.2]) := by
    intro y hy
    obtain ⟨m, hm, h⟩ := mem_mapM list hy
    obtain ⟨rfl, h⟩ := entry h
    exact ⟨hm, h⟩
  -- each update is an entry's
  have made : ∀ y ∈ M, ∀ u, On C y.1 u → Act (C y.1) u y.2.1 →
      Updates C c T 4 (a - T.base) y.1 u (.alu (.min 32 true), [arg (C y.1) u y.2.2 % 2 ^ 32]) := by
    intro y hy u on act
    obtain ⟨hm, s, z, line⟩ := back y hy
    simp only [Table.between, List.mem_filter, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hm
    obtain ⟨ch, h⟩ := S.runs (by omega) (by omega) on line act
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨a', ha, fp, hf, -⟩ := h
    obtain rfl : a = a' := S.flat.val ha
    obtain ⟨-, h⟩ := S.flat.elems (c := c) (t := u) (k := 4) (m := 1) (a := a) (by rw [Env.elems_one, hf]; rfl)
    simp only [List.range_one, List.map_cons, List.map_nil, Nat.zero_mul, Nat.add_zero, List.cons.injEq, and_true] at h
    exact ⟨on, _, _, line, act, h ▸ hf, _, rfl, rfl⟩
  have what : ∀ m u x, m ∈ T.between p B → Updates C c T 4 (a - T.base) m u x → ∃ y ∈ M, On C y.1 u ∧ Act (C y.1) u y.2.1 ∧
      x = (.alu (.min 32 true), [arg (C y.1) u y.2.2 % 2 ^ 32]) := by
    rintro m u x hm ⟨on, g, i, line, act, tc⟩
    obtain ⟨y, hy, h⟩ := mapM_mem list hm
    obtain ⟨rfl, _, _, line'⟩ := entry h
    cases line.symm.trans line'
    obtain ⟨-, _, of, eq⟩ := tc
    simp only [List.map_cons, List.map_nil, Update.of, AtomOp.arity, AluOp.arity, List.length_singleton, Nat.reduceSub, ite_true, Option.some.injEq] at of
    cases of; cases eq
    exact ⟨y, hy, on, act, rfl⟩
  obtain ⟨v, hv, all⟩ := S.folded lo pB hi calm none' at_ bar (fun m hm u on => by
    obtain ⟨y, hy, h⟩ := mapM_mem list hm
    obtain ⟨rfl, _, _, line⟩ := entry h
    by_cases act : Act (C y.1) u y.2.1
    · exact .inr ⟨_, made y hy u on act⟩
    exact .inl (by simp only [Off, line]; exact fun h => absurd h act)) h (by decide)
  have low (t : Int) (m u x) (hm : m ∈ T.between p B) (up : Updates C c T 4 (a - T.base) m u x) (v) (hv : toInt 32 v ≤ t) :
      toInt 32 (updated x 4 v) ≤ t := by
    obtain ⟨y, -, -, -, rfl⟩ := what m u x hm up
    rw [updated_min]
    split <;> simp only [wrap] at * <;> omega
  refine ⟨v, hv, all (fun v => toInt 32 v ≤ toInt 32 v0) (.inl le_rfl) (low _), fun y hy u on act =>
    all (fun v => toInt 32 v ≤ toInt 32 (arg (C y.1) u y.2.2)) (.inr ⟨y.1, u, _, (back y hy).1, made y hy u on act, fun v => ?_⟩) (low _), ?_⟩
  · rw [updated_min]
    split <;> simp only [wrap] at * <;> omega
  have small : v0 < 2 ^ 32 := by have := h.1; rwa [cells_length] at this
  refine all (fun v => v = v0 ∨ ∃ y ∈ M, ∃ u, On C y.1 u ∧ Act (C y.1) u y.2.1 ∧ v = arg (C y.1) u y.2.2 % 2 ^ 32) (.inl (.inl rfl))
    fun m u x hm up v hv => ?_
  obtain ⟨y, hy, on, act, rfl⟩ := what m u x hm up
  rw [updated_min]
  split
  · exact .inr ⟨y, hy, u, on, act, Nat.mod_mod _ _⟩
  have : v < 2 ^ 32 := by
    rcases hv with hv | ⟨_, _, _, _, _, hv⟩
    · omega
    rw [hv]; exact Nat.mod_lt _ (by decide)
  rwa [Nat.mod_eq_of_lt this]

end Lachesis.Lockstep
