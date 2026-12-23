import Proofs.Snapshot.Sampling.Lockstep.Record
import Proofs.Snapshot.Sampling.Lockstep.Sweep
import Proofs.Kit.Lines
import Proofs.Kit.Deterministic
import Proofs.Kit.Warp.Transfer

/-!
# The equation of an executed line

After a sweep ticks line `p`, the registers satisfy the line's equation: a computation's result is its operation on its
sources, a load's the number in memory, a shuffle's the source lane's operand, a reduction's the fold over the warp. Each
lemma states it between the CTA before the line, `C p`, and after it, `C (p + 1)`; `Sweep.kept` carries each register to
any later line up to its next write. `line% S on p q` does all of this: it reads line `p` from the table and gives its
equation with every register it can at `C q`.
-/

namespace Lachesis.Lockstep
open Front hiding Line
open Project Flow Warp

/-! ## Operands -/

/-- An operand's number where the registers hold `f`. -/
def valueOf (f : Nat → Nat) : Src Nat → Nat
  | .reg x => f x
  | .imm n | .shared n => n
  | .disp x w k => ofInt w (f x + k)

/-- The number an operand holds, 0 where it has none. -/
def read (s : State) : Src Nat → Nat := valueOf fun x => (s.regs x).getD 0

/-- The number thread `u` reads at an operand. -/
def arg {N : Nat} (C : Cfg N) (u : Fin N) : Src Nat → Nat := read (C.st u)

section
variable {N : Nat} {C : Cfg N} {u : Fin N}
@[simp] theorem arg_reg {x : Nat} : arg C u (.reg x) = V C u x := rfl
@[simp] theorem arg_imm {n : Nat} : arg C u (.imm n) = n := rfl
@[simp] theorem arg_shared {n : Nat} : arg C u (.shared n) = n := rfl
@[simp] theorem arg_disp {x w : Nat} {k : Int} (h : 0 ≤ k) : arg C u (.disp x w k) = (V C u x + k.toNat) % 2 ^ w := by
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le h
  exact ofInt_natCast w (V C u x + k)
end

/-- The thread of `u`'s warp at lane `j`. -/
def mate {N : Nat} (u : Fin N) (j : Nat) : Fin N :=
  if h : 32 * (u.val / 32) + j % 32 < N then ⟨_, h⟩ else u

theorem mate_val {N : Nat} (warps : N % 32 = 0) (u : Fin N) {j : Nat} (hj : j < 32) :
    (mate u j).val = 32 * (u.val / 32) + j := by
  have := u.isLt
  rw [mate, dite_eq_left (by omega)]
  simp [Nat.mod_eq_of_lt hj]

/-! The source lanes of the shuffles over a whole warp (`c = 31`; `up` with `c = 0`). -/

theorem shfl_up (u : Nat) {n : Nat} (h : n < 32) :
    shflSrc .up (u % 32) n 0 = if n ≤ u % 32 then (u % 32 - n, true) else (u % 32, false) :=
  (by decide : ∀ l < 32, ∀ n < 32, shflSrc .up l n 0 = if n ≤ l then (l - n, true) else (l, false)) _ (Nat.mod_lt _ (by decide)) n h

theorem shfl_down (u : Nat) {n : Nat} (h : n < 32) :
    shflSrc .down (u % 32) n 31 = if u % 32 + n < 32 then (u % 32 + n, true) else (u % 32, false) :=
  (by decide : ∀ l < 32, ∀ n < 32, shflSrc .down l n 31 = if l + n < 32 then (l + n, true) else (l, false)) _
    (Nat.mod_lt _ (by decide)) n h

theorem shfl_bfly (u : Nat) {n : Nat} (h : n < 32) : shflSrc .bfly (u % 32) n 31 = (u % 32 ^^^ n, true) :=
  (by decide : ∀ l < 32, ∀ n < 32, shflSrc .bfly l n 31 = (l ^^^ n, true)) _ (Nat.mod_lt _ (by decide)) n h

theorem shfl_idx (u n : Nat) : shflSrc .idx (u % 32) n 31 = (n % 32, true) := shflSrc_idx_last (by decide) (by decide)

/-- Byte `j` of CTA `c`'s shared array. -/
def cell {ℓ : KLaunch} (c : Fin ℓ.nctas) {d : KDecoded} (T : Table d) (j : Nat) : Loc := .byte T.array (some (c.val, none)) j

/-- Its bytes `n` to `n + k - 1`. -/
def cells {ℓ : KLaunch} (c : Fin ℓ.nctas) {d : KDecoded} (T : Table d) (k n : Nat) : List Loc := (List.range k).map fun j => cell c T (n + j)

variable {ℓ : KLaunch} {d : KDecoded} {T : Table d} {c : Fin ℓ.nctas} {b e p q : Nat} {u : Fin ℓ.nthreads}

theorem Flat.window (F : Flat T ℓ) (c t : Nat) : (ℓ.env d c t).window = 0 := by
  change ℓ.clusters.rank c * _ = 0
  simp [KLaunch.clusters, F.one]

theorem Flat.val (F : Flat T ℓ) {t : Nat} {s : State} {a : Src Nat} {n : Nat} (h : s.val (ℓ.env d c t) a = some n) :
    read s a = n := by
  cases a <;> simp only [TState.val, F.window, Nat.zero_add, Option.some.injEq] at h
  case reg => simp [read, valueOf, h]
  case disp x w k => cases hv : s.regs x <;> simp [hv] at h; simp [read, valueOf, hv, h]
  all_goals exact h

theorem Flat.vals (F : Flat T ℓ) {t : Nat} {s : State} {xs : List (Src Nat)} {ns : List Nat}
    (h : xs.mapM (s.val (ℓ.env d c t)) = some ns) : xs.map (read s) = ns := vals_of (fun _ _ _ => F.val) h

/-! ## The shared array -/

/-- **An address of the array** names its byte, where the array is aligned as asked; no other address names one. -/
theorem Flat.locate (F : Flat T ℓ) (c t al n : Nat) : (ℓ.env d c t).locate (.sp .shared) al n =
    if T.base ≤ n ∧ n < T.base + T.size ℓ.dyn ∧ T.align % al = 0 ∧ (n - T.base) % al = 0 then
      some (.byte T.array (some (c, none)) (n - T.base)) else none := by
  have room := F.room
  have rank : ℓ.clusters.rank c = 0 := by simp [KLaunch.clusters, F.one]
  have pos : 0 < PTX.ctaSharedWindow := by decide
  have inside : n / PTX.ctaSharedWindow = 0 ↔ n < PTX.ctaSharedWindow := by simp [Nat.div_eq_zero_iff, pos.ne']
  change ℓ.locate d c t (.sp .shared) al n = _
  simp only [KLaunch.locate, Vars.locateIn, rank, inside]
  by_cases lt : n < PTX.ctaSharedWindow
  · rw [ite_eq_left lt, Nat.mod_eq_of_lt lt]; exact T.shared ..
  rw [ite_eq_right lt, ite_eq_right (by omega)]

theorem Flat.elems (F : Flat T ℓ) {t k m a : Nat} {fps : List (List Loc)}
    (h : (ℓ.env d c t).elems (.sp .shared) k m a = some fps) :
    T.base ≤ a ∧ fps = (List.range m).map fun i => cells c T k (a - T.base + i * k) := by
  simp only [Env.elems, F.locate, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨_, first, h⟩ := h
  have lo : T.base ≤ a := by
    by_contra no
    rw [ite_eq_right (fun h => no h.1)] at first
    cases first
  refine ⟨lo, (Option.some.inj (h.symm.trans ?_))⟩
  refine mapM_some fun i hi => mapM_some fun j hj => ?_
  obtain ⟨fp, -, hfp⟩ := mapM_mem h hi
  obtain ⟨l, -, hl⟩ := mapM_mem hfp hj
  split_ifs at hl ⊢ with ok
  simp only [cell, Option.some.injEq, Loc.byte.injEq, true_and]
  omega

/-- Writing distinct registers in turn leaves each with its value. -/
theorem fold_set {A : Type} (f g : A → Nat) {xs : List A} (one : (xs.map f).Nodup) (s : State) {a : A} (m : a ∈ xs) :
    (xs.foldl (fun t a => t.set (f a) (g a)) s).regs (f a) = some (g a) := by
  induction xs generalizing s with
  | nil => cases m
  | cons y xs ih =>
    obtain ⟨out, one⟩ := List.nodup_cons.mp one
    rcases List.mem_cons.mp m with rfl | m
    · rw [List.foldl_cons, foldl_set_regs f g (W := xs.map f) out (fun b hb => List.mem_map_of_mem hb)]
      simp
    exact ih one _ m

/-- **What a warp standing at a collective offers**, from what each lane does. -/
theorem offers_of (F : Flat T ℓ) {C : Cfg ℓ.nthreads} {x : Fin ℓ.nthreads → Nat}
    (here : ∀ v : Fin ℓ.nthreads, v.val / 32 = u.val / 32 → offer (ℓ.env d c v) (C.st v) = some ⟨p, x v⟩) :
    offers ℓ d c C.st u = fun q => some ⟨p, x (mate u q.val)⟩ := by
  funext q
  have at_ := mate_val F.warps u q.isLt
  have := F.warps
  have := u.isLt
  have := q.isLt
  have h : 32 * (u.val / 32) + q.val < ℓ.nthreads := by omega
  have same : (⟨_, h⟩ : Fin ℓ.nthreads) = mate u q.val := Fin.ext at_.symm
  rw [offers, dite_eq_left h]
  change offer (ℓ.env d c (⟨_, h⟩ : Fin ℓ.nthreads).val) _ = _
  rw [same, here _ (by omega)]

/-- The operand a shuffle or a reduction offers. -/
def offered : Instr Nat → Option (Src Nat)
  | .shfl _ _ _ a .. | .redux _ _ _ a _ => some a
  | _ => none

theorem offer_operand (F : Flat T ℓ) {C : Cfg ℓ.nthreads} {i : Instr Nat} {a : Src Nat} (line : T.line p = some (none, i))
    (data : offered i = some a) (on : (C.st u).pc = p) {n : Nat} (hn : (C.st u).val (ℓ.env d c u) a = some n) :
    offer (ℓ.env d c u) (C.st u) = some ⟨p, arg C u a % 2 ^ 32⟩ := by
  rw [offer, Table.site line on, arg, F.val hn]
  cases i <;> cases data <;> simp [hn, on]

/-! ## The equations -/

/-- **A thread at a line** executes the instruction where the guard lets it, and does nothing where not. -/
theorem acts {C : Cfg ℓ.nthreads} (on : (C.st u).pc = p) {g : Guard Nat} {i : Instr Nat} (line : T.line p = some (g, i))
    {r : StepOut Loc} {z : State} (v : Valid (ℓ.env d c u) (C.st u) r z) : Act C u g ∧ Took (ℓ.env d c u) (C.st u) i r z ∨
      ¬Act C u g ∧ r = ⟨[], []⟩ ∧ z = (C.st u).adv := by
  rcases ran (Table.site line on) v with ⟨hg, h⟩ | ⟨hg, h⟩
  · exact .inl ⟨(act_iff hg).mp rfl, h⟩
  exact .inr ⟨fun a => Bool.noConfusion ((act_iff hg).mpr a), h⟩

namespace Sweep
variable {C : Nat → Cfg ℓ.nthreads} {r : Nat → Fin ℓ.nthreads → StepOut Loc} {g : Guard Nat}

/-- Where the guard lets it, the thread runs the instruction. -/
theorem runs (S : Sweep T c b e C r) (lo : b ≤ p) (hi : p < e) (on : On C p u) {i : Instr Nat}
    (line : T.line p = some (g, i)) (act : Act (C p) u g) : Took (ℓ.env d c u) ((C p).st u) i (r p u) ((C (p + 1)).st u) :=
  ((acts on line (S.step lo hi on).1).resolve_right fun h => h.1 act).2

/-- Where the guard does not, the line does nothing. -/
theorem idles (S : Sweep T c b e C r) (lo : b ≤ p) (hi : p < e) (on : On C p u) {i : Instr Nat}
    (line : T.line p = some (g, i)) (act : ¬Act (C p) u g) : r p u = ⟨[], []⟩ ∧ (C (p + 1)).st u = ((C p).st u).adv :=
  ((acts on line (S.step lo hi on).1).resolve_left fun h => act h.1).2

/-- A register computation gives its result on its sources. -/
theorem alu (S : Sweep T c b e C r) (lo : b ≤ p) (hi : p < e) (on : On C p u) {o : AluOp} {x : Nat} {xs : List (Src Nat)}
    (line : T.line p = some (g, .alu o x xs)) (act : Act (C p) u g) :
    o.gives (xs.map (arg (C p) u)) (V (C (p + 1)) u x) = true := by
  obtain ⟨n, h⟩ := S.runs lo hi on line act
  simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨ns, hn, h⟩ := h
  simp only [Option.guard_eq_some', Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨-, hg, -, z⟩ := h
  rw [arg, S.flat.vals hn, V, ← z]
  simpa [TState.adv] using hg.2

/-- One whose result the model leaves no choice in. -/
theorem alu_eq (S : Sweep T c b e C r) (lo : b ≤ p) (hi : p < e) (on : On C p u) {o : AluOp} {x : Nat} {xs : List (Src Nat)}
    (line : T.line p = some (g, .alu o x xs)) (act : Act (C p) u g) (det : detOp o = true) :
    V (C (p + 1)) u x = o.apply (xs.map (arg (C p) u)) := by
  have := S.alu lo hi on line act
  simpa [AluOp.gives, detOp_unspec det] using this

/-- An approximate computation gives a result within PTX's bound. -/
theorem approx (S : Sweep T c b e C r) (lo : b ≤ p) (hi : p < e) (on : On C p u) {o : Float.Fn} {ftz : Bool} {x : Nat} {xs : List (Src Nat)}
    (line : T.line p = some (g, .approx o ftz x xs)) (act : Act (C p) u g) : Float.Holds o ftz (xs.map (arg (C p) u)) (V (C (p + 1)) u x) := by
  obtain ⟨⟨⟨vs, n⟩, holds⟩, h⟩ := S.runs lo hi on line act
  simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Float.stepApprox, Option.pure_def, Option.some.injEq, Prod.mk.injEq,
    Option.ite_none_right_eq_some] at h
  obtain ⟨ns, hn, -, -, _, ⟨rfl, rfl⟩, -, z⟩ := h
  rw [arg, S.flat.vals hn, V, ← z]
  simpa [TState.adv, TState.set] using holds

/-- An unpacked word's parts. -/
theorem unpack (S : Sweep T c b e C r) (lo : b ≤ p) (hi : p < e) (on : On C p u) {w : Nat} {xs : List Nat} {a : Src Nat}
    (line : T.line p = some (g, .unpack w xs a)) (act : Act (C p) u g) :
    ∀ y ∈ xs.zipIdx, V (C (p + 1)) u y.1 = arg (C p) u a / 2 ^ (y.2 * w) % 2 ^ w := by
  obtain ⟨n, h⟩ := S.runs lo hi on line act
  simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨n, hn, -, z⟩ := h
  intro y hy
  rw [arg, S.flat.val hn, V, ← z]
  have := fold_set (fun y : Nat × Nat => y.1) (fun y => bits n (y.2 * w) w) (xs := xs.zipIdx)
    (by rw [show (fun y : Nat × Nat => y.1) = Prod.fst from rfl, List.zipIdx_map_fst]; exact Table.nodup line) ((C p).st u) hy
  exact congrArg (·.getD 0) this

/-- A load's results are the numbers memory holds at its elements' bytes. -/
theorem ld (S : Sweep T c b e C r) (lo : b ≤ p) (hi : p < e) (on : On C p u) {sem : Strength Rd} {sp : Win} {k : Nat}
    {xs : List Nat} {a : Src Nat} (line : T.line p = some (g, .ld sem sp k xs a)) (act : Act (C p) u g) :
    ∃ fps, (ℓ.env d c u).elems sp k xs.length (arg (C p) u a) = some fps ∧
      ∀ y ∈ xs.zipIdx, ∀ fp, fps[y.2]? = some fp → Holds (C p).mem fp (V (C (p + 1)) u y.1) := by
  obtain ⟨cs, h⟩ := S.runs lo hi on line act
  simp only [Instr.step, loadStep, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨n, hn, fps, hf, h⟩ := h
  simp only [Option.guard_eq_some', Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨-, ⟨len, all⟩, hr, hz⟩ := h
  refine ⟨fps, by rw [arg, S.flat.val hn]; exact hf, fun y hy fp at_ => ?_⟩
  have site := List.mk_mem_zipIdx_iff_getElem?.mp hy
  obtain ⟨v, hv⟩ : ∃ v, cs[y.2]? = some v :=
    ⟨_, List.getElem?_eq_getElem (len ▸ (List.getElem?_eq_some_iff.mp site).1)⟩
  have got : V (C (p + 1)) u y.1 = v.2 := by
    have pair : (y.1, v) ∈ xs.zip cs := List.mem_iff_getElem?.mpr ⟨y.2, List.getElem?_zip_eq_some.mpr ⟨site, hv⟩⟩
    have := fold_set (A := Nat × Val × Nat) (fun y => y.1) (fun y => y.2.2) (xs := xs.zip cs)
      (by rw [List.map_fst_zip (by omega)]; exact Table.nodup line) ((C p).st u) pair
    rw [V, ← hz]
    simp only [TState.adv, this, Option.getD_some]
  obtain ⟨m, num, holds⟩ := (S.step lo hi on).2.1.loads _ (by rw [← hr]; exact List.mem_singleton_self _) fp sem v.1
    (List.mem_map.mpr ⟨(fp, v), List.mem_iff_getElem?.mpr ⟨y.2, List.getElem?_zip_eq_some.mpr ⟨at_, hv⟩⟩, rfl⟩)
  have size : fp.length = k := by
    simp only [Env.elems, Option.bind_eq_bind, Option.bind_eq_some_iff] at hf
    obtain ⟨-, -, hf⟩ := hf
    obtain ⟨j, -, hj⟩ := mem_mapM hf (List.mem_of_getElem? at_)
    simpa using (mapM_getElem? hj).1
  have load := all v (List.mem_of_getElem? hv)
  rw [num, Loaded] at load
  rw [got, load, ← size, Nat.mod_eq_of_lt holds.1]
  exact holds

/-- A load of the shared array. -/
theorem ld_shared (S : Sweep T c b e C r) (lo : b ≤ p) (hi : p < e) (on : On C p u) {sem : Strength Rd} {k : Nat}
    {xs : List Nat} {a : Src Nat} (line : T.line p = some (g, .ld sem (.sp .shared) k xs a)) (act : Act (C p) u g) :
    ∀ y ∈ xs.zipIdx, Holds (C p).mem (cells c T k (arg (C p) u a - T.base + y.2 * k)) (V (C (p + 1)) u y.1) := by
  obtain ⟨fps, at_, all⟩ := S.ld lo hi on line act
  obtain ⟨-, rfl⟩ := S.flat.elems at_
  intro y hy
  have lt := (List.getElem?_eq_some_iff.mp (List.mk_mem_zipIdx_iff_getElem?.mp hy)).1
  exact all y hy _ (by simp [lt])

/-- At a shuffle or a reduction each lane of the warp stands there and offers its operand. -/
theorem offers_eq (S : Sweep T c b e C r) (lo : b ≤ p) (hi : p < e) (on : On C p u) {i : Instr Nat} {a : Src Nat}
    (line : T.line p = some (g, i)) (data : offered i = some a) :
    offers ℓ d c (C p).st u = fun q => some ⟨p, arg (C p) (mate u q.val) a % 2 ^ 32⟩ := by
  have meets : i.mask.isSome := by cases i <;> cases data <;> rfl
  have ⟨g', _⟩ := (S.can p lo hi ⟨u, on⟩).warp g i ((T.at_ p).trans line) meets
  subst g'
  refine offers_of S.flat (x := fun v => arg (C p) v a % 2 ^ 32) fun v hv => ?_
  have on := S.together lo hi on line meets hv.symm
  obtain ⟨_, h⟩ := S.runs lo hi on line trivial
  obtain ⟨n, hn⟩ : ∃ n, ((C p).st v).val (ℓ.env d c v) a = some n := by
    cases i <;> cases data <;> simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff] at h <;> exact ⟨_, h.choose_spec.1⟩
  exact offer_operand S.flat line data on hn

private theorem answered (S : Sweep T c b e C r) (lo : b ≤ p) (hi : p < e) (on : On C p u) {i : Instr Nat} {x : Nat}
    {mt : Meet} {o ok : Bool} {rest : List (List (Ev Loc))} {t : Option State}
    (h : meetStep (ℓ.env d c u) ((C p).st u) i x o mt rest t ok = some (r p u, (C (p + 1)).st u)) :
    mt.1 = offers ℓ d c (C p).st u ∧ ∃ s, t = some s ∧ ((C (p + 1)).st u).regs = s.regs := by
  obtain ⟨met, s, rfl, regs⟩ := meetStep_unfaulted h (S.step lo hi on).2.2
  obtain ⟨st, m, m'⟩ := met.mem
  exact ⟨(S.step lo hi on).2.1.meets st m _ _ _ m', s, rfl, regs⟩

/-- A shuffle gives the source lane's operand, and whether the source is in range. -/
theorem shfl (S : Sweep T c b e C r) (lo : b ≤ p) (hi : p < e) (on : On C p u) {md : ShflMode} {x y : Nat}
    {a k m full' : Src Nat} (line : T.line p = some (none, .shfl md x y a k m full')) :
    let j := shflSrc md (u.val % 32) (arg (C p) u k) (arg (C p) u m)
    V (C (p + 1)) u x = arg (C p) (mate u j.1) a % 2 ^ 32 ∧ V (C (p + 1)) u y = j.2.toNat := by
  obtain ⟨mt, h⟩ := S.runs lo hi on line trivial
  simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨_, -, nk, hk, nm, hm, h⟩ := h
  obtain ⟨ins, s, hs, regs⟩ := answered S lo hi on h
  have two := Table.nodup line
  simp only [Instr.dsts, List.nodup_cons, List.mem_singleton] at two
  rw [ins, S.offers_eq lo hi on line rfl] at hs
  simp only [Option.map_some, Option.some.injEq] at hs
  rw [show arg (C p) u k = nk from S.flat.val hk, show arg (C p) u m = nm from S.flat.val hm]
  have lane : (ℓ.env d c u).lane.val = u.val % 32 := rfl
  rw [lane] at hs
  subst hs
  have wrap : ∀ j, mate u (j % 32) = mate u j := fun j => by simp [mate]
  have bit : ∀ b : Bool, (if b = true then 1 else 0) = b.toNat := by decide
  simp only [V, regs, set_regs, two.1, ite_true, ite_false, Option.getD_some, wrap, bit, and_self]

/-- A reduction folds the warp's operands, in lane order. -/
theorem redux (S : Sweep T c b e C r) (lo : b ≤ p) (hi : p < e) (on : On C p u) {o : AluOp} {z x : Nat} {a m : Src Nat}
    (line : T.line p = some (none, .redux o z x a m)) :
    V (C (p + 1)) u x = (List.range 32).foldl (fun s j => o.apply [s, arg (C p) (mate u j) a % 2 ^ 32]) z := by
  obtain ⟨mt, h⟩ := S.runs lo hi on line trivial
  simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨_, -, h⟩ := h
  obtain ⟨ins, s, hs, regs⟩ := answered S lo hi on h
  obtain rfl := Option.some.inj hs
  rw [ins, S.offers_eq lo hi on line rfl] at regs
  rw [V, regs, set_regs, ite_eq_left rfl, Option.getD_some, reduxOf]
  simp only [Option.map_some, List.filterMap_eq_map', List.foldl_map, ← List.map_coe_finRange_eq_range]

end Sweep
end Lachesis.Lockstep
