import Proofs.Snapshot.Sampling.Lockstep.Static

/-!
# The accesses of a phase, by the lines that made them

`Phase` describes the accesses logged since the last barrier by the lines executed since (`Phase.on`), and the lines that may
still write before the next. Every access of the array goes to an address the launch fixes (`Fixed`), so what an access asks
for comes down to comparing addresses, one pair of lines at a time: `site_ld`, `site_st`, `site_atom`.
-/

namespace Lachesis.Lockstep
open Front hiding Line
open Project Flow Warp

variable {ℓ : KLaunch} {d : KDecoded} {T : Table d} {c : Fin ℓ.nctas} {b e p q : Nat} {u : Fin ℓ.nthreads}
  {C : Nat → Cfg ℓ.nthreads} {r : Nat → Fin ℓ.nthreads → StepOut Loc}

/-- **Where everyone stands at a branch and takes it alike**, whoever is at a line between it and its target tells that all
fell through. -/
theorem Sweep.past (S : Sweep T c b e C r) (lo : b ≤ p) (all : ∀ v, On C p v) {g : Guard Nat} {t : Nat}
    (line : T.line p = some (g, .bra t)) (alike : ∀ v w, Act (C p) v g → Act (C p) w g) (pq : p < q) (qt : q < t) (hi : q ≤ e)
    (on : On C q u) (v : Fin ℓ.nthreads) : On C (p + 1) v :=
  S.fell lo (by omega) (all v) line fun act =>
    (S.taken lo (by omega) (all u) line (alike v u act)).2 q pq qt hi on

/-! ## The accesses of the phase, by their lines -/

/-- The first address and the size of the shared memory an instruction reads or writes. -/
def area (v : Src Nat → Nat) (i : Instr Nat) : Option (Nat × Nat) := (Phase.reaches i).map fun y => (v y.2.1, y.2.2)

theorem area_span {v : Src Nat → Nat} {i : Instr Nat} {x : Nat × Nat} (h : span v i = some x) :
    area v i = some x ∧ stores i = true := by
  unfold span at h
  split at h <;> cases h
  exact ⟨by simp [area, *], Phase.reaches_stores ‹_›⟩

/-- `n` bytes at `s` and `w` bytes at `a` are apart. -/
def Apart (s n a w : Nat) : Prop := s + n ≤ a ∨ a + w ≤ s

/-- The lines of `[p, q)` that access the shared array. -/
def Table.array_ (T : Table d) (p q : Nat) : List Nat :=
  (List.range' p (q - p)).filter fun m => (T.line m).any fun l => (Phase.reaches l.2).isSome

variable {W : Written T} {K : Fixed T} {R : Reach T}

/-- **The phase at line `s`**: the accesses logged that touch the array are reads from byte `far` on, or those lines `D` made;
and only lines among `L` may still write in it. -/
structure Phase (R : Reach T) (c : Fin ℓ.nctas) (C : Nat → Cfg ℓ.nthreads) (r : Nat → Fin ℓ.nthreads → StepOut Loc) (s far : Nat)
    (D L : List Nat) : Prop where
  log : ∀ v fp k, (C s).log v fp k → (∀ j, cell c T j ∈ fp → far ≤ j ∧ k = .read) ∨ ∃ m ∈ D, On C m v ∧ Acc (r m v) fp k
  near : ∀ v, ∀ m ∈ R.near ((C s).head v).pc, m ∈ L

namespace Phase
variable {s far : Nat} {D L : List Nat}

theorem mono (ph : Phase R c C r s far D L) {D' L' : List Nat} (h1 : ∀ m ∈ D, m ∈ D') (h2 : ∀ m ∈ L, m ∈ L') :
    Phase R c C r s far D' L' :=
  ⟨fun v fp k h => (ph.log v fp k h).imp id fun ⟨m, hm, h⟩ => ⟨m, h1 m hm, h⟩, fun v m hm => h2 m (ph.near v m hm)⟩

/-- A thread's accesses of the array at a line, by the fixed registers. -/
theorem touch (S : Sweep T c b e C r) (snd : Sound (c := c) W K (C b)) (lo : b ≤ p) (hi : p < e) (on : On C p u) {fp : List Loc} {k : Kind}
    (acc : Acc (r p u) fp k) {j : Nat} (m : cell c T j ∈ fp) : ∃ g i y, T.line p = some (g, i) ∧ touches (ℓ.env d c u) (read ((C p).st u)) i fp k ∧
      reaches i = some y ∧ valueOf (K.val c u) y.2.1 ≤ T.base + j ∧ T.base + j < valueOf (K.val c u) y.2.1 + y.2.2 ∧ (k ≠ .read → y.1 = true) := by
  obtain ⟨⟨g, i⟩, line, -⟩ := S.goes lo hi on
  obtain ⟨act, tc⟩ := (S.acc lo hi on line fp k).mp acc
  obtain ⟨wr, w, kk, m', a, fps, ac, hf, hm, w'⟩ := touches_access tc
  obtain ⟨-, rfl, h1, h2⟩ := cell_in S.flat (access_ok (Table.lineOk_of line) ac).1 hf hm m
  rw [((S.sound snd lo hi.le).rough u).address S.flat line (S.runs lo hi on line act) ac (.inr rfl)] at h1 h2
  exact ⟨g, i, (wr, a, kk * m'), line, tc, by simp [reaches, ac], h1, h2, w'⟩

/-- Later in the same phase, the lines executed since have accessed the array too. -/
theorem on (S : Sweep T c b e C r) (snd : Sound (c := c) W K (C b)) (ph : Phase R c C r s far D L) (none' : T.open_ s p = true)
    (lo : b ≤ s) (sp : s ≤ p) (hi : p ≤ e) : Phase R c C r p far (D ++ T.array_ s p) L := by
  refine ⟨fun v fp k h => ?_, fun v m hm => ?_⟩
  · rcases (S.logged none' lo sp hi v fp k).mp h with h | ⟨m, h1, h2, on, acc⟩
    · exact (ph.log v fp k h).imp id fun ⟨m, hm, h⟩ => ⟨m, List.mem_append_left _ hm, h⟩
    by_cases any : ∃ j, cell c T j ∈ fp
    · obtain ⟨j, hj⟩ := any
      obtain ⟨g, i, y, line, -, re, -⟩ := touch S snd (by omega) (by omega) on acc hj
      refine .inr ⟨m, List.mem_append_right _ (List.mem_filter.mpr ⟨List.mem_range'_1.mpr ⟨h1, by omega⟩, ?_⟩), on, acc⟩
      rw [line, Option.any_some, re]; rfl
    exact .inl fun j hj => absurd ⟨j, hj⟩ any
  refine ph.near v m ?_
  have : (C p).head = (C s).head := S.along (P := fun p => (C p).head = (C s).head) lo sp hi rfl
    (fun m h1 h2 tick ih => by rw [tick.head, ite_eq_right (Table.no_bar none' h1 h2)]; exact ih) fun m _ same _ ih => by rw [same]; exact ih
  rwa [this] at hm

/-- **A phase begins** past a barrier where everybody stands, though the CTA be empty. -/
theorem start (R : Reach T) (S : Sweep T c b e C r) (lo : b ≤ p) (hi : p < e) (all : ∀ v, On C p v)
    (line : T.line p = some (none, .bar (.imm 0) (.imm 0) .sync)) (far : Nat) :
    Phase R c C r (p + 1) far [] (R.near (p + 1)) := by
  refine ⟨fun v fp k h => absurd h ((S.bar lo hi (all v) line).2.2 v fp k), fun v m hm => ?_⟩
  have at_ : BarAt d p := (T.at_ p).trans line
  rw [(S.tick p lo hi ⟨v, all v⟩).head, ite_eq_left at_] at hm
  rwa [show ((C (p + 1)).st v).pc = p + 1 from S.next lo hi (all v) line rfl] at hm

theorem area_reaches {v : Src Nat → Nat} {i : Instr Nat} {s n : Nat} (h : area v i = some (s, n)) :
    ∃ a, reaches i = some (stores i, a, n) ∧ v a = s := by
  obtain ⟨⟨wr, a, n⟩, re, eq⟩ := Option.map_eq_some_iff.mp h
  cases eq
  exact ⟨a, by rw [reaches_stores re, re], rfl⟩

end Phase

/-- The accesses of the array the lines `D` make. -/
def Table.reaches (T : Table d) (D : List Nat) : List (Bool × Src Nat × Nat) :=
  D.filterMap fun m => (T.line m).bind fun l => Phase.reaches l.2

theorem Table.reaches_mem {D : List Nat} {m : Nat} (hm : m ∈ D) {g : Guard Nat} {i : Instr Nat} (line : T.line m = some (g, i))
    {y : Bool × Src Nat × Nat} (h : Phase.reaches i = some y) : y ∈ T.reaches D :=
  List.mem_filterMap.mpr ⟨m, hm, by simp [line, h]⟩

/-- The address and the size of the global memory each of the lines `D` writes. -/
def Table.far (T : Table d) (D : List Nat) : List (Src Nat × Nat) :=
  D.filterMap fun m => (T.line m).bind fun l => match access l.2 with
    | some (true, .sp .global, k, m, a) => some (a, k * m)
    | _ => none

/-- A byte of global memory that a line writes is at the address the launch fixes for it. -/
theorem wrote_heap {K : Fixed T} (F : Flat T ℓ) {l : Loc} (heap : ∀ nm pl b, l ≠ .byte nm pl b)
    {t : Fin ℓ.nctas × Fin ℓ.nthreads} {m : Nat} (hm : m ∈ T.writers) {g : Guard Nat} {i : Instr Nat} (line : T.line m = some (g, i))
    (w : wrote (ℓ.env d t.1 t.2) (valueOf (K.val t.1 t.2)) i l) :
    ∃ y ∈ T.far T.writers, ∃ j < y.2, ℓ.allocLoc 1 (valueOf (K.val t.1 t.2) y.1 + j) = some l := by
  obtain ⟨w, k, n, a, fps, ac, hf, fp, m1, m2⟩ := w
  obtain ⟨ok, no⟩ := access_ok (Table.lineOk_of line) ac
  simp only [Env.elems, Option.bind_eq_bind, Option.bind_eq_some_iff] at hf
  obtain ⟨-, -, hf⟩ := hf
  obtain ⟨i', hi, hf⟩ := mem_mapM hf m1
  obtain ⟨j, hj, hf⟩ := mem_mapM hf m2
  have : (i' + 1) * k ≤ k * n := by rw [Nat.mul_comm k]; exact Nat.mul_le_mul_right _ (List.mem_range.mp hi)
  rw [Nat.succ_mul] at this
  have := List.mem_range.mp hj
  have near := (near_locate ok hf).1
  unfold winOk at ok
  split at ok
  · obtain ⟨_, _, rfl⟩ := near; exact absurd rfl (heap _ _ _)
  · refine ⟨(a, k * n), List.mem_filterMap.mpr ⟨m, hm, by simp [line, ac]⟩, i' * k + j, by omega, ?_⟩
    change ℓ.locate d t.1 t.2 (.sp .global) 1 _ = some l at hf
    rw [← Nat.add_assoc]
    simp only [KLaunch.locate] at hf
    split at hf
    · rename_i at_
      simp only [Vars.locateIn, Vars.locate] at at_
      obtain ⟨v, -, h⟩ := List.exists_of_findSome?_eq_some at_
      cases hf
      split_ifs at h
      cases h
      exact absurd rfl (heap _ _ _)
    exact hf
  · exact absurd rfl (no rfl)
  · cases ok

variable {W : Written T} {K : Fixed T} {R : Reach T} {far : Nat} {D L : List Nat}

/-- The operand is a register the launch fixes, written on every way to line `p`, or no register. -/
def fixedAt (W : Written T) (K : Fixed T) (p : Nat) (a : Src Nat) : Bool := Src.known K.set a && Src.known (W.known p) a

theorem Sound.arg {C : Cfg ℓ.nthreads} (h : Sound (c := c) W K C) {u : Fin ℓ.nthreads} (on : (C.st u).pc = p)
    (inside : p < d.body.length) {a : Src Nat} (fixed : fixedAt W K p a = true) : arg C u a = valueOf (K.val c u) a := by
  obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp fixed
  cases a with
  | reg x => exact h.value on inside h1 h2
  | disp x w k => simp only [Lockstep.arg, read, valueOf]; rw [show ((C.st u).regs x).getD 0 = _ from h.value on inside h1 h2]
  | imm n => rfl
  | shared n => rfl

/-- What the instruction writes of the array is away from `w` bytes at address `a`. -/
private theorem not_wrote (F : Flat T ℓ) {c' : Fin ℓ.nctas} {t w a : Nat} {v : Src Nat → Nat} {i : Instr Nat} (ok : lineOk i = true)
    (lo : T.base ≤ a) {l : Loc} (hl : l ∈ cells c T w (a - T.base))
    (away : c' = c → ∀ y, Phase.reaches i = some y → y.1 = true → Apart (v y.2.1) y.2.2 a w) : ¬wrote (ℓ.env d c' t) v i l := by
  rintro ⟨_, k, m, a', _, ac, hf, _, m1, m2⟩
  obtain ⟨j, hj, rfl⟩ := mem_cells.mp hl
  obtain ⟨rfl, rfl, h1, h2⟩ := cell_in F (access_ok ok ac).1 hf m1 m2
  rcases away rfl (true, a', k * m) (by simp [Phase.reaches, ac]) rfl with h | h <;> dsimp only at h <;> omega

/-- An access logged of the `w` bytes at address `a` is a read from byte `far` on, or one of the lines `D`'s, at its address. -/
theorem Phase.made (S : Sweep T c b e C r) (snd : Sound (c := c) W K (C b)) (ph : Phase R c C r p far D L) (pe : p ≤ e)
    (range : ∀ m ∈ D, b ≤ m ∧ m < p) {a w : Nat} (lo : T.base ≤ a) {v : Fin ℓ.nthreads} {fp : List Loc} {k : Kind} (hl : (C p).log v fp k)
    (h : ∃ l ∈ cells c T w (a - T.base), l ∈ fp) : k = .read ∧ T.base + far < a + w ∨ ∃ m ∈ D, On C m v ∧ ∃ g i y, T.line m = some (g, i) ∧
      touches (ℓ.env d c v) (read ((C m).st v)) i fp k ∧ Phase.reaches i = some y ∧ ¬Apart (valueOf (K.val c v) y.2.1) y.2.2 a w ∧
        (k ≠ .read → y.1 = true) := by
  obtain ⟨l, l1, l2⟩ := h
  obtain ⟨j, hj, rfl⟩ := mem_cells.mp l1
  rcases ph.log v fp k hl with h' | ⟨m, hm, on, acc⟩
  · exact .inl ⟨(h' _ l2).2, by have := (h' _ l2).1; omega⟩
  obtain ⟨m1, m2⟩ := range m hm
  obtain ⟨g, i, y, line, tc, re, h1, h2, st⟩ := touch S snd m1 (by omega) on acc l2
  exact .inr ⟨m, hm, on, g, i, y, line, tc, re, by unfold Apart; omega, st⟩

/-- No line of the phase has written the `w` bytes at address `a`. -/
theorem Phase.calm (S : Sweep T c b e C r) (snd : Sound (c := c) W K (C b)) (ph : Phase R c C r p far D L) (pe : p ≤ e)
    (range : ∀ m ∈ D, b ≤ m ∧ m < p) {a w : Nat} (lo : T.base ≤ a)
    (h : ∀ m ∈ D, ∀ g i, T.line m = some (g, i) → stores i = true → ∀ v, On C m v → ∀ s n,
      area (valueOf (K.val c v)) i = some (s, n) → s + n ≤ a ∨ a + w ≤ s) : Calm (C p) c T w (a - T.base) := by
  intro v fp k hl touch
  rcases ph.made S snd pe range lo hl touch with h' | ⟨m, hm, on, g, i, y, line, -, re, near, st⟩
  · exact h'.1
  by_contra no
  exact near (h m hm g i line ((Phase.reaches_stores re).trans (st no)) v on _ _ (by rw [area, re]; rfl))

section
variable (S : Sweep T c b p C r) (snd : Sound (c := c) W K (C b)) (lo : b ≤ p) (inside : p < d.body.length)
  (ph : Phase R c C r p far D L) (range : D.all (fun m => Nat.ble b m && Nat.blt m p) = true)
include S snd lo inside ph range

/-- **A load of the array**, line against line: the lines that wrote in the phase and those that still may, elsewhere. -/
theorem site_ld {g : Guard Nat}
    {sem : Strength Rd} {k : Nat} {xs : List Nat} {a : Src Nat} (line : T.line p = some (g, .ld sem (.sp .shared) k xs a))
    (fixed : (fixedAt W K p a && Nat.blt 0 (k * xs.length) && Nat.beq (T.align % (k * xs.length)) 0) = true)
    (who : Fin ℓ.nthreads → Prop) (here : ∀ u, On C p u → who u)
    (at_ : ∀ u, who u → InArray T ℓ (valueOf (K.val c u) a) (k * xs.length))
    (full : ∀ u, who u → ∀ i < xs.length, ∃ v, Holds (C p).mem (cells c T k (valueOf (K.val c u) a - T.base + i * k)) v)
    (done : ∀ y ∈ T.reaches D, y.1 = true → ∀ u v : Fin ℓ.nthreads, who u →
      Apart (valueOf (K.val c v) y.2.1) y.2.2 (valueOf (K.val c u) a) (k * xs.length))
    (still : ∀ y ∈ T.reaches L, y.1 = true → ∀ u v : Fin ℓ.nthreads, who u → v ≠ u →
      Apart (valueOf (K.val c v) y.2.1) y.2.2 (valueOf (K.val c u) a) (k * xs.length)) : Can d c p (C p) := by
  simp only [Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at fixed
  simp only [List.all_eq_true, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at range
  have now := S.sound snd lo le_rfl
  refine can_ld_of S.flat R now line ph.near fun u on _ => ?_
  have in' := at_ u (here u on)
  rw [now.arg on inside fixed.1.1]
  refine ⟨_, S.flat.elems_some in' fixed.1.2 fixed.2, fun fp mem => ?_⟩
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp mem
  refine ⟨full u (here u on) i (List.mem_range.mp hi), fun l hl => ?_⟩
  have hl := elem_mem (List.mem_range.mp hi) hl
  refine ⟨fun v fp' k' log m => ph.calm S snd le_rfl range in'.lo (fun m hm g i line st v _ s n ar => ?_) v fp' k' log ⟨l, hl, m⟩,
    fun ⟨c', v⟩ ne m wr near g' j hm => not_wrote S.flat (Table.lineOk_of hm) in'.lo hl fun e y re st => ?_⟩
  · obtain ⟨a', re, rfl⟩ := Phase.area_reaches ar
    exact done _ (Table.reaches_mem hm line re) st u v (here u on)
  · subst e
    exact still y (Table.reaches_mem (near rfl) hm re) st u v (here u on) fun e => ne (by rw [e])

/-- **A store to the array**, line against line: the phase's accesses there are the thread's own reads, and threads storing
together store elsewhere or the same. -/
theorem site_st {g : Guard Nat}
    {sem : Strength Wr} {k : Nat} {xs : List (Src Nat)} {a : Src Nat} (line : T.line p = some (g, .st sem (.sp .shared) k a xs))
    (fixed : (fixedAt W K p a && Nat.blt 0 (k * xs.length) && Nat.beq (T.align % (k * xs.length)) 0) = true)
    (who : Fin ℓ.nthreads → Prop) (here : ∀ u, On C p u → who u)
    (at_ : ∀ u, who u → InArray T ℓ (valueOf (K.val c u) a) (k * xs.length) ∧ valueOf (K.val c u) a + k * xs.length ≤ T.base + far)
    (done : ∀ y ∈ T.reaches D, ∀ u v : Fin ℓ.nthreads, who u → y.1 = false ∧ v = u ∨
      Apart (valueOf (K.val c v) y.2.1) y.2.2 (valueOf (K.val c u) a) (k * xs.length))
    (beside : ∀ u v, u ≠ v → who u → who v → Apart (valueOf (K.val c v) a) (k * xs.length) (valueOf (K.val c u) a) (k * xs.length) ∨
      valueOf (K.val c v) a = valueOf (K.val c u) a ∧ (On C p u → On C p v →
        ∀ x ∈ xs, arg (C p) u x % 2 ^ (8 * k) = arg (C p) v x % 2 ^ (8 * k))) : Can d c p (C p) := by
  simp only [Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at fixed
  simp only [List.all_eq_true, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at range
  have now := S.sound snd lo le_rfl
  have eq : ∀ u, On C p u → read ((C p).st u) a = valueOf (K.val c u) a := fun u on => now.arg on inside fixed.1.1
  -- it accesses its elements, each written its operand
  have foot : ∀ {u}, On C p u → ∀ {fp kd}, touches (ℓ.env d c u) (read ((C p).st u)) (.st sem (.sp .shared) k a xs) fp kd → ∃ i x, xs[i]? = some x ∧
      i < xs.length ∧ fp = cells c T k (valueOf (K.val c u) a - T.base + i * k) ∧ kd = .write (arg (C p) u x % 2 ^ (8 * k)) := by
    rintro u on fp kd ⟨fps, hf, i, x, at_, hx, rfl⟩
    rw [eq u on] at hf
    obtain ⟨-, rfl⟩ := S.flat.elems hf
    have lt := (List.getElem?_eq_some_iff.mp hx).1
    rw [List.getElem?_map, List.getElem?_range lt] at at_
    cases at_
    exact ⟨i, x, hx, lt, rfl, rfl⟩
  refine can_data S.flat R now line rfl ph.near (fun u on _ => ?_) (fun u on _ fp kd tc v fp' k' log => ?_)
    (fun u v on on' _ _ fp kd fp' kd' t1 t2 => ?_) (fun u on _ fp tc => ?_) (fun u on _ fp y' k' tc => ?_)
    (fun u on _ fp kd tc l hl t ne m wr g' j hm => ?_)
  · have line' : T.line ((C p).st u).pc = some (g, .st sem (.sp .shared) k a xs) := by rw [show ((C p).st u).pc = p from on]; exact line
    obtain ⟨n, hn⟩ := (now.good u).value line' (env := ℓ.env d c u) (a := a) (by simp [operands])
    obtain ⟨ns, hns⟩ := (now.good u).values line' (env := ℓ.env d c u) (xs := xs) fun x hx => List.mem_cons_of_mem _ hx
    have el := S.flat.elems_some (c := c) (t := u) (at_ u (here u on)).1 fixed.1.2 fixed.2
    rw [← eq u on, S.flat.val hn] at el
    refine ⟨_, ((C p).st u).adv, ⟨(), by
      simp only [Instr.step, hn, el, hns, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
      rfl⟩, fits_of fun st m e he => ?_, (now.good u).1⟩
    cases List.mem_singleton.mp m
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp he
    simp
  · obtain ⟨i, x, -, lt, rfl, rfl⟩ := foot on tc
    refine or_iff_not_imp_left.mpr fun touch => .inl ?_
    push Not at touch
    obtain ⟨l, m1, m2⟩ := touch
    rcases ph.made S snd le_rfl range (at_ u (here u on)).1.lo log ⟨l, elem_mem lt m2, m1⟩ with h | ⟨m, hm, -, g, i, y, line, -, re, near, st⟩
    · have := (at_ u (here u on)).2; omega
    obtain ⟨no, rfl⟩ := (done y (Table.reaches_mem hm line re) u v (here u on)).resolve_right near
    exact ⟨by_contra fun k' => by simp [st k'] at no, .inr rfl⟩
  · obtain ⟨i, x, hx, lt, rfl, rfl⟩ := foot on t1
    obtain ⟨j, y, hy, lt', rfl, rfl⟩ := foot on' t2
    have same : valueOf (K.val c v) a = valueOf (K.val c u) a → (∀ x ∈ xs, arg (C p) u x % 2 ^ (8 * k) = arg (C p) v x % 2 ^ (8 * k)) →
        Compat u (cells c T k (valueOf (K.val c u) a - T.base + i * k)) (.write (arg (C p) u x % 2 ^ (8 * k))) v
          (cells c T k (valueOf (K.val c v) a - T.base + j * k)) (.write (arg (C p) v y % 2 ^ (8 * k))) := by
      intro eq vals
      rw [eq]
      by_cases ij : i = j
      · subst ij
        cases hx.symm.trans hy
        exact .inr (.inr (.inl ⟨rfl, _, rfl, by rw [vals x (List.mem_of_getElem? hx)]⟩))
      exact .inl (elem_apart ij)
    by_cases uv : u = v
    · subst uv; exact same rfl fun _ _ => rfl
    have l1 := (at_ u (here u on)).1.lo
    have l2 := (at_ v (here v on')).1.lo
    rcases beside u v uv (here u on) (here v on') with h | ⟨eq, vals⟩
    · refine .inl fun l m1 m2 => ?_
      obtain ⟨x1, h1, rfl⟩ := mem_cells.mp (elem_mem lt m1)
      have := cell_mem.mp (elem_mem lt' m2)
      unfold Apart at h
      omega
    exact same eq (vals on on')
  · obtain ⟨_, _, _, _, _, no⟩ := foot on tc
    cases no
  · obtain ⟨_, _, _, _, _, no⟩ := foot on tc
    cases no
  · obtain ⟨i, x, -, lt, rfl, -⟩ := foot on tc
    exact not_wrote S.flat (Table.lineOk_of hm) (at_ u (here u on)).1.lo (elem_mem lt hl) fun eq => absurd eq ne

omit inside in
/-- **An atomic on a word of the array**, line against line: the phase's accesses there are atomics on it. -/
theorem site_atom {g : Guard Nat}
    {sem : Strength (Rd × Wr)} {k y n : Nat} {o : AluOp} {x : Src Nat}
    (line : T.line p = some (g, .atom sem (.sp .shared) k (.alu o) y (.shared n) [x]))
    (fixed : (Nat.blt 0 k && Nat.beq (T.align % k) 0 && Nat.beq o.arity 2) = true) (at_ : InArray T ℓ n k) (lt : n + k ≤ T.base + far)
    (done : ∀ m ∈ D, ∀ g i, T.line m = some (g, i) →
      (∃ s o y xs, i = .atom s (.sp .shared) k o y (.shared n) xs) ∨
        ∀ y, Phase.reaches i = some y → ∀ v : Fin ℓ.nthreads, Apart (valueOf (K.val c v) y.2.1) y.2.2 n k)
    (full : ∃ v, Holds (C p).mem (cells c T k (n - T.base)) v) : Can d c p (C p) := by
  simp only [Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at fixed
  simp only [List.all_eq_true, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at range
  have now := S.sound snd lo le_rfl
  have word : ∀ t : Nat, (ℓ.env d c t).bytes (.sp .shared) k k n = some (cells c T k (n - T.base)) := fun t => by
    have := S.flat.elems_some (c := c) (t := t) (m := 1) ((Nat.mul_one k).symm ▸ at_) (by simpa using fixed.1.1) (by simpa using fixed.1.2)
    rw [Env.elems_one] at this
    obtain ⟨_, h1, h2⟩ := Option.map_eq_some_iff.mp this
    rw [h1, List.singleton_inj.mp h2]
    simp
  have foot : ∀ {t : Nat} {s : State} {sem o y xs fp kd}, touches (ℓ.env d c t) (read s) (.atom sem (.sp .shared) k o y (.shared n) xs) fp kd →
      fp = cells c T k (n - T.base) ∧ ∃ x, kd = .atom x k := by
    rintro t s sem o y xs fp kd ⟨hf, x', -, rfl⟩
    exact ⟨Option.some.inj (hf.symm.trans (word t)), x', rfl⟩
  refine can_data S.flat R now line rfl ph.near (fun u on _ => ?_) (fun u on _ fp kd tc v fp' k' log => ?_)
    (fun u v on on' _ _ fp kd fp' kd' t1 t2 => ?_) (fun u on _ fp tc => ?_) (fun u on _ fp y' k' tc => ?_)
    (fun u on _ fp kd tc l hl t ne m wr g' j hm => ?_)
  · obtain ⟨v, hv⟩ := (now.good u).value (by rw [show ((C p).st u).pc = p from on]; exact line) (env := ℓ.env d c u) (a := x) (by simp [operands])
    have hn : ((C p).st u).val (ℓ.env d c u) (.shared n) = some n := by simp [TState.val, S.flat.window]
    refine ⟨_, (((C p).st u).set y 0).adv, ⟨(.num 0, 0), by
      simp only [Instr.step, hn, word, hv, List.mapM_cons, List.mapM_nil, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
        List.map_cons, List.map_nil]
      exact Option.bind_eq_some_iff.mpr ⟨(), (Option.guard_eq_some' _).mpr (by simp [Loaded, AtomOp.arity, fixed.2]), rfl⟩⟩, fits_of (by simp), (now.good u).1⟩
  · obtain ⟨rfl, x, rfl⟩ := foot tc
    refine or_iff_not_imp_left.mpr fun touch => .inr (.inr ?_)
    push Not at touch
    obtain ⟨l, m1, m2⟩ := touch
    rcases ph.made S snd le_rfl range at_.lo log ⟨l, m2, m1⟩ with h | ⟨m, hm, -, g, i, y, line, tc, re, near, -⟩
    · omega
    obtain ⟨s, o, y, xs, rfl⟩ := (done m hm g i line).resolve_right fun h => near (h _ re v)
    obtain ⟨rfl, x', rfl⟩ := foot tc
    exact ⟨rfl, ⟨x', k, rfl⟩, x, k, rfl⟩
  · obtain ⟨rfl, x, rfl⟩ := foot t1
    obtain ⟨rfl, x', rfl⟩ := foot t2
    exact .inr (.inr (.inr ⟨rfl, ⟨x, k, rfl⟩, x', k, rfl⟩))
  · obtain ⟨-, _, no⟩ := foot tc
    cases no
  · obtain ⟨rfl, -⟩ := foot tc
    exact full
  · obtain ⟨rfl, -⟩ := foot tc
    exact not_wrote S.flat (Table.lineOk_of hm) at_.lo hl fun eq => absurd eq ne
end

end Lachesis.Lockstep
