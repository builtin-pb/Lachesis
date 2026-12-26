import Kernels.Sampler.Facts
import Kernels.Sampler.Lockstep.Read

/-! # The sampling kernel's accesses, collectives and barriers, line by line -/

namespace Lachesis.Sampler
open text (program decoded)
open Front Lockstep Lockstep.Read

/-- What the host fixes of a launch that the kernel's addresses rest on. -/
structure Shape (ℓ : KLaunch) : Prop where
  admits : ℓ.Admits program
  block : ℓ.block = (1024, 1, 1)
  grid : ℓ.grid.2 = (1, 1)
  cluster : ℓ.cluster = (1, 1, 1)
  dyn : ℓ.dyn = 2080

variable {ℓ : KLaunch} {c : Fin ℓ.nctas} {u : Fin ℓ.nthreads}

theorem keep32 {v : Nat} (h : v < 2 ^ 32) : v % 4294967296 = v := Nat.mod_eq_of_lt h

theorem Shape.threads (H : Shape ℓ) : ℓ.nthreads = 1024 := by simp [KLaunch.nthreads, H.block, PTX.vol]

theorem Shape.flat (H : Shape ℓ) : Flat table ℓ where
  one := H.cluster
  warps := by rw [H.threads]
  room := by rw [H.dyn]; decide

theorem Shape.lt (H : Shape ℓ) (u : Fin ℓ.nthreads) : u.val < 1024 := H.threads ▸ u.isLt

/-! ## The registers the launch fixes -/

set_option maxRecDepth 8000 in
private theorem special (c : Fin ℓ.nctas) (u : Fin ℓ.nthreads) {x : Nat} {r : PTX.SReg} (lt : x < 3) (h : program.sregs[x]? = some r) :
    fixed.val c u x = sregOf ℓ.clusters ℓ.block ℓ.gridid c (ℓ.env program c u) r := by
  rw [fixed.val_start c u (by rw [show program.sregs.length = 3 from by by_reduction]; exact lt)]
  change ((program.sregs[x]?).map _).getD 0 = _
  simp only [h, Option.map_some, Option.getD_some]
  rfl

set_option maxRecDepth 8000 in
private theorem masked : ∀ t < 1024, t / 8 &&& 124 = 4 * (t / 32) := by decide

section
variable (H : Shape ℓ) (c : Fin ℓ.nctas) (u : Fin ℓ.nthreads)
include H

theorem r0 : fixed.val c u 0 = c := by
  have h := c.isLt
  rw [special c u (by decide) (r := .ctaid .x) (by by_reduction)]
  have : ℓ.grid.1 = ℓ.nctas := by simp [KLaunch.nctas, PTX.vol, H.grid]
  simp only [sregOf, coord, pos, KLaunch.clusters, this]
  exact Nat.mod_eq_of_lt h

theorem r1 : fixed.val c u 1 = u := by
  rw [special c u (by decide) (r := .tid .x) (by by_reduction)]
  have := H.lt u
  simp [sregOf, coord, pos, H.block]; omega

omit H in
theorem r2 : fixed.val c u 2 = u % 32 := by
  rw [special c u (by decide) (r := .laneid) (by by_reduction)]
  rfl

theorem r150 : fixed.val c u 150 = 1024 + 4 * (u / 32) := by
  have h := H.lt u
  rw [fixed% fixed c u 150, r1 H, Nat.mod_eq_of_lt (a := u.val) (by omega), masked _ h]; omega

theorem r153 : fixed.val c u 153 = 1024 + 4 * u := by
  have h := H.lt u
  rw [fixed% fixed c u 153, r1 H]; omega

theorem r154 : fixed.val c u 154 = 1024 + u := by
  have h := H.lt u
  rw [fixed% fixed c u 154, r1 H]; omega

theorem r155 : fixed.val c u 155 = 1024 + 8 * (u / 32) := by
  have h := H.lt u
  rw [fixed% fixed c u 155, r1 H, Nat.mod_eq_of_lt (a := u.val) (by omega), masked _ h]; omega

/-! The lane, and the thread's successor to a power of two: which lanes a scan's step moves. -/

omit H in
private theorem low (x k : Nat) : x &&& (2 ^ k - 1) = x % 2 ^ k := Nat.and_two_pow_sub_one_eq_mod x k

theorem r152 : fixed.val c u 152 = u % 32 := by
  rw [fixed% fixed c u 152, r1 H, show 31 = 2 ^ 5 - 1 from rfl, low]; omega
theorem r156 : fixed.val c u 156 = u % 2 := by
  rw [fixed% fixed c u 156, r1 H, show 1 = 2 ^ 1 - 1 from rfl, low]; omega
theorem r157 : fixed.val c u 157 = (u + 1) % 4 := by
  have h := H.lt u
  rw [fixed% fixed c u 157, r1 H, show 3 = 2 ^ 2 - 1 from rfl, low]; omega
theorem r158 : fixed.val c u 158 = (u + 1) % 8 := by
  have h := H.lt u
  rw [fixed% fixed c u 158, r1 H, show 7 = 2 ^ 3 - 1 from rfl, low]; omega
theorem r159 : fixed.val c u 159 = (u + 1) % 16 := by
  have h := H.lt u
  rw [fixed% fixed c u 159, r1 H, show 15 = 2 ^ 4 - 1 from rfl, low]; omega
theorem r160 : fixed.val c u 160 = (u + 1) % 32 := by
  have h := H.lt u
  rw [fixed% fixed c u 160, r1 H, show 31 = 2 ^ 5 - 1 from rfl, low]; omega

/-! The parameters' registers hold the arguments. -/

omit H in
/-- Line `i` loads parameter `i` to register `i + 3`. -/
noncomputable def loads (i : Nat) : Bool := match table.line i, program.params[i]? with
  | some (none, .ld _ (.sp .param) k [x] (.imm a)), some q => Nat.beq x (i + 3) && Nat.beq q.size k && program.bytes k k a == some (q.locs k)
  | _, _ => false

omit H c u in
private theorem loads_at {i : Nat} (ok : loads i = true) : ∃ sem q a, program.params[i]? = some q ∧
    table.line i = some (none, .ld sem (.sp .param) q.size [i + 3] (.imm a)) ∧ program.bytes q.size q.size a = some (q.locs q.size) := by
  unfold loads at ok
  split at ok
  swap
  · cases ok
  rename_i sem k x a q line hq
  simp only [Bool.and_eq_true, Nat.beq_eq, beq_iff_eq] at ok
  obtain ⟨⟨rfl, rfl⟩, hb⟩ := ok
  exact ⟨sem, q, a, hq, line, hb⟩

omit c u in
/-- The launch puts each argument at its parameter. -/
private theorem argument {i : Nat} {q : Var} (hq : program.params[i]? = some q) : Holds (ℓ.init program) (q.locs q.size) (ℓ.args.getD i 0) := by
  have names : (program.params.map (·.name)).Nodup :=
    table.plain.names.sublist (List.Sublist.map _ List.filter_sublist)
  have len := H.admits.args
  have small := H.admits.sizes
  have lt : i < ℓ.args.length := by rw [len]; exact (List.getElem?_eq_some_iff.mp hq).1
  have here : (program.params.zip ℓ.args)[i]? = some (q, ℓ.args[i]) :=
    List.getElem?_zip_eq_some.mpr ⟨hq, List.getElem?_eq_getElem lt⟩
  have found : (program.params.zip ℓ.args).find? (·.1.name == q.name) = some (q, ℓ.args[i]) := by
    cases h : (program.params.zip ℓ.args).find? (·.1.name == q.name) with
    | none => exact absurd (List.find?_eq_none.mp h _ (List.mem_of_getElem? here)) (by simp)
    | some y =>
      have name := List.find?_some h
      obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp (List.mem_of_find?_eq_some h)
      obtain ⟨h1, h2⟩ := List.getElem?_zip_eq_some.mp hj
      have : i = j := (List.Nodup.getElem?_inj (by simpa using (List.getElem?_eq_some_iff.mp hq).1) names).mp (by
        simp only [List.getElem?_map, hq, h1, Option.map_some, Option.some.injEq]; have e : y.1.name = q.name := by simpa using name
        exact e.symm)
      subst this
      exact congrArg some (Option.some.inj (hj.symm.trans here))
  have num := small q _ (List.mem_of_getElem? here)
  have size : (q.locs q.size).length = q.size := by simp [Var.locs]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem lt]
  refine ⟨by rw [size, Nat.pow_mul]; exact num, fun j l hj => ?_⟩
  rw [KLaunch.init_locs found j l hj, bits, Nat.pow_mul]; rfl

theorem param {i : Nat} (ok : (fixed.order.any (Nat.beq i) && loads i) = true) : fixed.val c u (i + 3) = ℓ.args.getD i 0 := by
  obtain ⟨hf, ok⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨sem, q, a, hq, line, hb⟩ := loads_at ok
  exact (fixed.val_param c u hf line hb).unique (argument H hq)

omit u in
/-- **A parameter's load is sound**, and gives the argument. -/
theorem can_param {i : Nat} (ok : loads i = true) {C : Cfg ℓ.nthreads} (snd : Sound (c := c) written fixed C) : Can program c i C := by
  obtain ⟨sem, q, a, hq, line, hb⟩ := loads_at ok
  refine can_ld_kept H.flat reach snd line (L := (List.finRange ℓ.nthreads).flatMap fun v => reach.near (C.head v).pc)
    (fun v m hm => List.mem_flatMap.mpr ⟨v, List.mem_finRange v, hm⟩) fun v _ _ => ⟨[q.locs q.size], ?_, fun fp m => ?_⟩
  · change (ℓ.env program c v).elems (.sp .param) q.size 1 a = _
    rw [Env.elems_one, (KLaunch.kenv ℓ program c v).bytes _ _ _ _ hb]; rfl
  · obtain rfl := List.mem_singleton.mp m
    exact ⟨fun l hl => untouched_param (bytes_param hb l hl), _, argument H hq⟩

theorem loaded {i b e : Nat} (ok : loads i = true) {C : Nat → Cfg ℓ.nthreads} {r : Nat → Fin ℓ.nthreads → StepOut Loc}
    (S : Sweep table c b e C r) (snd : Sound (c := c) written fixed (C b)) (lo : b ≤ i) (hi : i < e) (on : On C i u) :
    V (C (i + 1)) u (i + 3) = ℓ.args.getD i 0 := by
  obtain ⟨sem, q, a, hq, line, hb⟩ := loads_at ok
  obtain ⟨fps, hf, all⟩ := S.ld lo hi on line trivial
  have at_ : (ℓ.env program c u).elems (.sp .param) q.size 1 a = some [q.locs q.size] := by
    rw [Env.elems_one, (KLaunch.kenv ℓ program c u).bytes _ _ _ _ hb]; rfl
  cases hf.symm.trans at_
  refine Lockstep.Holds.unique (all (i + 3, 0) (by simp) _ rfl) ⟨(argument H hq).1, fun j l h => ?_⟩
  rw [((S.sound snd lo hi.le).kept l (untouched_param (bytes_param hb l (List.mem_of_getElem? h)))).1]
  exact (argument H hq).2 j l h

/-- The rows' address, the outputs' and the vocabulary. -/
theorem r3 : fixed.val c u 3 = ℓ.args.getD 0 0 := param H c u (i := 0) (by by_reduction)
theorem r6 : fixed.val c u 6 = ℓ.args.getD 3 0 := param H c u (i := 3) (by by_reduction)
theorem r7 : fixed.val c u 7 = ℓ.args.getD 4 0 := param H c u (i := 4) (by by_reduction)
theorem r11 : fixed.val c u 11 = ℓ.args.getD 8 0 := param H c u (i := 8) (by by_reduction)

/-- The registers that hold the outputs' addresses. -/
theorem out_regs (small : ℓ.args.getD 3 0 + 4 * ℓ.nctas ≤ 2 ^ 64 ∧ ℓ.args.getD 4 0 + ℓ.nctas ≤ 2 ^ 64) :
    (fixed.val c u 1000 = ℓ.args.getD 3 0 + 4 * c ∧ fixed.val c u 1576 = ℓ.args.getD 3 0 + 4 * c) ∧
      fixed.val c u 1001 = ℓ.args.getD 4 0 + c ∧ fixed.val c u 1577 = ℓ.args.getD 4 0 + c := by
  have lt := c.isLt
  have B1 : c.val < 2 ^ 31 := by
    have := H.admits.grid.1
    have e : ℓ.grid.1 = ℓ.nctas := by simp [KLaunch.nctas, PTX.vol, H.grid]
    omega
  have p4 : ofInt 64 (product 32 false c 4) = 4 * c := by
    have : product 32 false c 4 = ((4 * c.val : Nat) : Int) := by simp [product]; omega
    rw [this, ofInt_natCast]; omega
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rw [fixed% fixed c u 1000, r0 H, r6 H, p4]; omega
  · rw [fixed% fixed c u 1576, r0 H, r6 H, p4]; omega
  · rw [fixed% fixed c u 1001, r0 H, r7 H]; omega
  · rw [fixed% fixed c u 1577, r0 H, r7 H]; omega

/-- **What a line writes of global memory** is its CTA's token or its flag. -/
theorem wrote_out {l : Loc} (heap : ∀ nm pl b, l ≠ .byte nm pl b)
    (small : ℓ.args.getD 3 0 + 4 * ℓ.nctas ≤ 2 ^ 64 ∧ ℓ.args.getD 4 0 + ℓ.nctas ≤ 2 ^ 64) {t : Fin ℓ.nctas × Fin ℓ.nthreads} {m : Nat}
    (hm : m ∈ table.writers) {g : Lachesis.Guard Nat} {i : Instr Nat} (line : table.line m = some (g, i))
    (w : wrote (ℓ.env program t.1 t.2) (valueOf (fixed.val t.1 t.2)) i l) :
    (∃ j < 4, ℓ.allocLoc 1 (ℓ.args.getD 3 0 + 4 * t.1 + j) = some l) ∨ ℓ.allocLoc 1 (ℓ.args.getD 4 0 + t.1) = some l := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := out_regs H t.1 t.2 small
  have far := wrote_heap heap hm line w
  revert far
  reaches
  simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left, value_disp, le_refl, h1, h2, h3, h4,
    Int.toNat_zero, Nat.add_zero]
  have := t.1.isLt
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  rintro (h | ⟨j, hj, h⟩ | h | ⟨j, hj, h⟩)
  · exact .inl h
  · exact .inr (by rwa [show j = 0 by omega] at h)
  · exact .inl h
  · exact .inr (by rwa [show j = 0 by omega] at h)

/-- **Global bytes the kernel does not write**: none but its CTAs' tokens and flags. -/
theorem untouched {l : Loc} (heap : ∀ nm pl b, l ≠ .byte nm pl b)
    (small : ℓ.args.getD 3 0 + 4 * ℓ.nctas ≤ 2 ^ 64 ∧ ℓ.args.getD 4 0 + ℓ.nctas ≤ 2 ^ 64)
    (away : ∀ c' : Fin ℓ.nctas, (∀ j < 4, ℓ.allocLoc 1 (ℓ.args.getD 3 0 + 4 * c' + j) ≠ some l) ∧
      ℓ.allocLoc 1 (ℓ.args.getD 4 0 + c') ≠ some l) : Untouched (ℓ := ℓ) fixed l := fun t _ hm _ _ line w =>
  (wrote_out H heap small hm line w).elim (fun ⟨j, hj, h⟩ => (away t.1).1 j hj h) (away t.1).2

end

/-! ## Accesses of the array -/

/-- The least and the greatest address an operand has over the CTA's threads, and the step between two. -/
def extent : Src Nat → Nat × Nat × Nat
  | .shared n => (n, n, 0)
  | .disp 150 32 (.ofNat k) => (1024 + k, 1148 + k, 4)
  | .disp 153 32 (.ofNat k) => (1024 + k, 5116 + k, 4)
  | .disp 154 32 (.ofNat k) => (1024 + k, 2047 + k, 1)
  | .disp 155 32 (.ofNat k) => (1024 + k, 1272 + k, 8)
  | _ => (0, 2 ^ 64, 0)

/-- Whatever the threads, `w` bytes at the one operand's address and `n` at the other's are apart. -/
def clear (a : Src Nat) (w : Nat) (y : Src Nat × Nat) : Bool :=
  Nat.ble ((extent y.1).2.1 + y.2) (extent a).1 || Nat.ble ((extent a).2.1 + w) (extent y.1).1

/-- The operand names whole elements of `w` bytes in the array. -/
def placed (a : Src Nat) (w : Nat) : Bool :=
  Nat.ble 1024 (extent a).1 && Nat.ble ((extent a).2.1 + w) 3104 && Nat.beq (((extent a).1 - 1024) % w) 0 && Nat.beq ((extent a).2.2 % w) 0

theorem extent_of (H : Shape ℓ) (c : Fin ℓ.nctas) (u : Fin ℓ.nthreads) (a : Src Nat) (small : (extent a).2.1 < 2 ^ 32) :
    ∃ j, valueOf (fixed.val c u) a = (extent a).1 + j * (extent a).2.2 ∧ valueOf (fixed.val c u) a ≤ (extent a).2.1 := by
  have h := H.lt u
  have p : ∀ {x : Nat} {k : Nat}, valueOf (fixed.val c u) (.disp x 32 (.ofNat k)) = (fixed.val c u x + k) % 2 ^ 32 := fun {x k} => by
    simp only [value_disp (show (0 : Int) ≤ .ofNat k from Int.natCast_nonneg k)]; rfl
  unfold extent at *
  split at small <;> simp only at small ⊢
  · exact ⟨0, by simp [value_shared], by simp [value_shared]⟩
  · exact ⟨u / 32, by rw [p, r150 H]; omega, by rw [p, r150 H]; omega⟩
  · exact ⟨u, by rw [p, r153 H]; omega, by rw [p, r153 H]; omega⟩
  · exact ⟨u, by rw [p, r154 H]; omega, by rw [p, r154 H]; omega⟩
  · exact ⟨u / 32, by rw [p, r155 H]; omega, by rw [p, r155 H]; omega⟩
  · omega

theorem apart_of (H : Shape ℓ) (c : Fin ℓ.nctas) {a : Src Nat} {w : Nat} {y : Src Nat × Nat} (h : clear a w y = true)
    (small : (extent a).2.1 < 2 ^ 32 ∧ (extent y.1).2.1 < 2 ^ 32) (u v : Fin ℓ.nthreads) :
    Apart (valueOf (fixed.val c v) y.1) y.2 (valueOf (fixed.val c u) a) w := by
  obtain ⟨j, e1, h1⟩ := extent_of H c u a small.1
  obtain ⟨j', e2, h2⟩ := extent_of H c v y.1 small.2
  have l1 := Nat.le_add_right (extent a).1 (j * (extent a).2.2)
  have l2 := Nat.le_add_right (extent y.1).1 (j' * (extent y.1).2.2)
  rw [← e1] at l1; rw [← e2] at l2
  simp only [clear, Bool.or_eq_true, Nat.ble_eq] at h
  unfold Apart
  omega

theorem inside_of (H : Shape ℓ) (c : Fin ℓ.nctas) {a : Src Nat} {w : Nat} (h : placed a w = true) (u : Fin ℓ.nthreads) :
    InArray table ℓ (valueOf (fixed.val c u) a) w := by
  have dyn := H.dyn
  simp only [placed, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  obtain ⟨j, e, le⟩ := extent_of H c u a (by omega)
  refine ⟨?_, ?_, ?_⟩ <;> show _
  · change 1024 ≤ _; omega
  · change _ ≤ 1024 + ℓ.dyn; omega
  · change (_ - 1024) % w = 0
    rw [e, show (extent a).1 + j * (extent a).2.2 - 1024 = (extent a).1 - 1024 + j * (extent a).2.2 by omega, Nat.add_mod, h3,
      Nat.mul_mod, h4]
    simp

/-- The accesses `D` that `t` looks at are clear of `w` bytes at `a`. -/
noncomputable def clears (D : List Nat) (t : Bool → Bool) (a : Src Nat) (w : Nat) : Bool :=
  (table.reaches D).all fun y => !t y.1 || clear a w y.2 && Nat.blt (extent y.2.1).2.1 (2 ^ 32)

theorem apart_clears (H : Shape ℓ) (c : Fin ℓ.nctas) {D : List Nat} {t : Bool → Bool} {a : Src Nat} {w : Nat} (small : placed a w = true)
    (h : clears D t a w = true) {y : Bool × Src Nat × Nat} (hy : y ∈ table.reaches D) (ht : t y.1 = true) (u v : Fin ℓ.nthreads) :
    Apart (valueOf (fixed.val c v) y.2.1) y.2.2 (valueOf (fixed.val c u) a) w := by
  have := List.all_eq_true.mp h y hy
  simp only [ht, Bool.not_true, Bool.false_or, Bool.and_eq_true, Nat.blt_eq] at this
  simp only [placed, Bool.and_eq_true, Nat.ble_eq] at small
  exact apart_of H c this.1 ⟨by omega, this.2⟩ u v

variable {b p far k : Nat} {C : Nat → Cfg ℓ.nthreads} {r : Nat → Fin ℓ.nthreads → StepOut Loc} {D L : List Nat} {a : Src Nat}

/-- **A load of the array** at an address the launch fixes, from which the phase's stores, made or to come, keep away: memory
needs a number there. -/
theorem can_load (H : Shape ℓ) (S : Sweep table c b p C r) (snd : Sound (c := c) written fixed (C b)) (lo : b ≤ p)
    (inside : p < program.body.length) (ph : Lockstep.Phase reach c C r p far D L)
    (range : D.all (fun m => Nat.ble b m && Nat.blt m p) = true) {sem : Strength Rd} {xs : List Nat}
    (line : table.line p = some (none, .ld sem (.sp .shared) k xs a))
    (ok : (fixedAt written fixed p a && Nat.blt 0 (k * xs.length) && Nat.beq (table.align % (k * xs.length)) 0) = true)
    (at_ : placed a (k * xs.length) = true) (made : clears D id a (k * xs.length) = true) (due : clears L id a (k * xs.length) = true)
    (full : ∀ u, On C p u → ∀ i < xs.length, ∃ v, Holds (C p).mem (cells c table k (valueOf (fixed.val c u) a - 1024 + i * k)) v) :
    Can program c p (C p) :=
  site_ld S snd lo inside ph range line ok (On C p) (fun _ => id) (fun u _ => inside_of H c at_ u) full
    (fun _ hy st u v _ => apart_clears H c at_ made hy st u v) fun _ hy st u v _ _ => apart_clears H c at_ due hy st u v

/-- **A store to the array** at such an address, from which the phase's other accesses keep away: threads storing together
store elsewhere, or the same. -/
theorem can_store (H : Shape ℓ) (S : Sweep table c b p C r) (snd : Sound (c := c) written fixed (C b)) (lo : b ≤ p)
    (inside : p < program.body.length) (ph : Lockstep.Phase reach c C r p 65536 D L)
    (range : D.all (fun m => Nat.ble b m && Nat.blt m p) = true) {sem : Strength Wr} {xs : List (Src Nat)}
    (line : table.line p = some (none, .st sem (.sp .shared) k a xs))
    (ok : (fixedAt written fixed p a && Nat.blt 0 (k * xs.length) && Nat.beq (table.align % (k * xs.length)) 0) = true)
    (at_ : placed a (k * xs.length) = true) (made : clears D (fun _ => true) a (k * xs.length) = true)
    (beside : ∀ u v, u ≠ v → On C p u → On C p v → Apart (valueOf (fixed.val c v) a) (k * xs.length) (valueOf (fixed.val c u) a) (k * xs.length) ∨
      valueOf (fixed.val c v) a = valueOf (fixed.val c u) a ∧ ∀ x ∈ xs, arg (C p) u x % 2 ^ (8 * k) = arg (C p) v x % 2 ^ (8 * k)) :
    Can program c p (C p) :=
  site_st S snd lo inside ph range line ok (On C p) (fun _ => id)
    (fun u _ => ⟨inside_of H c at_ u, by have := (inside_of H c at_ u).hi; have : table.size ℓ.dyn = 2080 := H.dyn; omega⟩)
    (fun _ hy u v _ => .inr (apart_clears H c at_ made hy rfl u v))
    fun u v ne hu hv => (beside u v ne hu hv).imp id fun h => ⟨h.1, fun _ _ => h.2⟩

/-- No line from `p` up to `q` writes the `k` bytes at the array's byte `n`: each writer's address keeps away. -/
noncomputable def away (p q k n : Nat) : Bool := (table.between p q).all fun m => (table.line m).any fun l => match Phase.reaches l.2 with
  | some (_, a, w) => fixedAt written fixed m a && clear (.shared (1024 + n)) k (a, w) && Nat.blt (extent a).2.1 (2 ^ 32)
  | none => true

/-- **A number the array holds stays**, over any barriers, while the lines on the way write elsewhere. -/
theorem keep (H : Shape ℓ) {e q : Nat} (S : Sweep table c b e C r) (snd : Sound (c := c) written fixed (C b)) (lo : b ≤ p) (pq : p ≤ q)
    (hi : q ≤ e) (inside : q ≤ program.body.length) {n v : Nat} (calm : Calm (C p) c table k n) (ok : away p q k n = true)
    (small : n < 2 ^ 31) (h : Holds (C p).mem (cells c table k n) v) : Holds (C q).mem (cells c table k n) v := by
  refine S.keeps lo pq hi calm (fun m hm u on => ?_) h
  have ok := List.all_eq_true.mp ok m hm
  simp only [Table.between, List.mem_filter, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hm
  unfold Off
  cases line : table.line m with
  | none => trivial
  | some l =>
    obtain ⟨g, i⟩ := l
    intro _
    rw [line, Option.any_some] at ok
    cases sp : span (arg (C m) u) i with
    | none => trivial
    | some x =>
      obtain ⟨s, w⟩ := x
      obtain ⟨ar, -⟩ := area_span sp
      obtain ⟨a, re, rfl⟩ := Phase.area_reaches ar
      rw [re] at ok
      simp only [Bool.and_eq_true, Nat.blt_eq] at ok
      have := apart_of H c ok.1.2 ⟨show 1024 + n < 2 ^ 32 by omega, ok.2⟩ u u
      rw [← (S.sound snd (p := m) (by omega) (by omega)).arg on (by omega) ok.1.1, value_shared] at this
      exact this

end Lachesis.Sampler
