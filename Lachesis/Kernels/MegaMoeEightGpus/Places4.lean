import Kernels.MegaMoeEightGpus.Places3
import Kernels.MegaMoeEightGpus.PlacesA

/-! # What a wait for a tile of rows has heard

The tokens' loader waits at 1342 until its tile's word is 192. What it finds is the sum of the adds that have reached it by the word, from 0 on, which the calls before have left (`Opened`); the clearings come after it. And the adds of all rows of a tile are 192, of fewer less (`Arith.adds_all`): so it has heard every row's. -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C}

local notation "Nr" => rowsFor k C

/-! ## The words of a task -/

theorem told_keys : (∀ a ∈ taskT8, ∀ b ∈ taskT8, a.1 = b.1 → a.2 = b.2) ∧ ∀ a ∈ taskT8, a.2.length = 8 := by decide +kernel
/-- A word of a task is one number, -/
theorem World.word_one {c n x y y' : Nat} (h : W.Posted c n x y) (h' : W.Posted c n x y') : y = y' := by
  obtain ⟨u, iu, h⟩ := h
  obtain ⟨u', iu', h'⟩ := h'
  obtain ⟨rfl, rfl⟩ := told_one h h'
  obtain ⟨-, -, -, -, -, -, T, tm, a1, a2, rfl⟩ := h
  obtain ⟨-, -, -, -, -, -, T', tm', b1, b2, rfl⟩ := h'
  obtain rfl : T = T' := told_keys.1 _ a1 _ b1 rfl
  rw [a2] at b2; cases b2; rfl
/-- and a task has all eight. -/
theorem World.word_all {c n x y : Nat} (h : W.Posted c n x y) {x' : Nat} (hx : x' < 8) : ∃ y', W.Posted c n x' y' := by
  obtain ⟨u, iu, h1, h2, h3, h4, h5, h6, T, tm, a1, -⟩ := h
  have := told_keys.2 _ a1
  exact ⟨_, u, iu, h1, h2, h3, h4, h5, h6, T, T[x'], a1, List.getElem?_eq_getElem (by simp only at this; omega), rfl⟩

/-! ## The wait -/

theorem line1342 : line 1342 = (none, .spin (.strong .acquire .gpu) (.sp .global) 4 1017 (.disp 1016 64 0) [(.setp .ne 32 false, 1018, [.reg 1017, .reg 1013])] 1018 true) := by decide +kernel
/-- How often a tile's number goes into 640. -/
def tileQuoT : Term := .binary (.shr 32 false) (.binary (.mulHi 32 false) (.var 9892) (.lit 3435973837)) (.lit 9)
theorem line1342a : rd (bankAt 1342) (.disp 1016 64 0) = some (.disp (.binary (.add 64) (.binary (.add 64) (.var 1036) (.binary (.mulWide 32 false) (.binary (.sub 32) (.var 9892) (.binary (.mulLo 32) tileQuoT (.lit 640))) (.lit 4))) (.lit 37632)) 64 0) := by decide +kernel
theorem line1342b : rd (bankAt 1342) (.reg 1013) = some (.ternary (.madLo 32) tileQuoT (.lit 192) (.lit 192)) := by decide +kernel
theorem line1337 : line 1337 = (some (1012, true), .bra 1350) ∧ look (bankAt 1337) 1012 = some (.binary (.setp .ne 32 false) (.var 9884) (.lit 1)) ∧ headOf 1342 ≤ 1337 := by decide +kernel
theorem loader_role : (List.range 16).all (fun w => (List.range 2).all fun r => !(roleAt 1342).testBit (2 * w + r) || Nat.beq w 4) = true := by decide +kernel
theorem loader_fore : ∀ q < tlen, potOk (tab [(0, 286, 0), (1088, 1092, 0), (1211, 1227, 0), (1288, 1450, 0)]) [(1286, 1), (2392, 1), (3247, 1), (5774, 1), (6485, 1)] q = true := tab_ok (by decide +kernel)
theorem over_low : ∀ b < 640, AluOp.apply (.shr 32 false) [AluOp.apply (.mulHi 32 false) [b, 3435973837], 9] = 0 := by decide +kernel
theorem over_eval {ρ : Valuation} (h : ρ 9892 < 640) : tileQuoT.eval ρ = 0 := over_low _ h
theorem wait_adr {B b : Nat} (hb : b < 640) (hB : B + At.size ≤ 2 ^ 64) : (((B + b % 2 ^ 32 * (4 % 2 ^ 32)) % 2 ^ 64 + 37632) % 2 ^ 64 + 0) % 2 ^ 64 = B + (37632 + 4 * b) := by
  have : B + 41000 < 2 ^ 64 := lt_of_lt_of_le (Nat.add_lt_add_left (by unfold At.size; decide) B) hB
  omega

theorem clear_lines8 : (clears.all fun (p, _, _, o, two) => (match line p with | (none, .st .weak (.sp .global) w _ [.imm 0]) => Nat.beq w (bif two then 8 else 4) | _ => false) && (decide (o % 8 = 0) && Nat.ble o 16814848)) = true := by decide +kernel
theorem clear_days : ∀ q < tlen, potOk (tab [(0, 531, 0), (531, 785, 1), (785, 1088, 2), (6487, 6492, 1)]) [(530, 1), (784, 1), (3278, 1), (5803, 1)] q = true := tab_ok (by decide +kernel)
theorem clear_roles8 : ((List.range 303).all fun j => Nat.beq (roleAt (785 + j) / 2 ^ 8) 0) = true := by decide +kernel

private theorem binds {α β : Type} {x : Option α} {f : α → Option β} {b : β} : (x >>= f) = some b ↔ ∃ a, x = some a ∧ f a = some b := Option.bind_eq_some_iff

namespace World
/-- `a` is the add of a turn whose row goes to tile `m`: made at record `i` of thread `t`. -/
def AddAt (W : World k C) (m : Nat) (a : W.E) (t : Thread k) (i : Nat) : Prop := W.pc t i = 776 ∧ W.place t i / 192 = m ∧ ∃ j y, W.H.ev a = .own t (t, i) j y
def TileAdd (W : World k C) (m : Nat) (a : W.E) : Prop := ∃ t i, W.AddAt m a t i
/-- How much an add adds. -/
def amount (W : World k C) (a : W.E) : Nat := match W.H.ev a with | .own _ _ _ (.acc ⟨_, .rmw _ (.atom _ [x] _) _ _⟩) => x | _ => 0

/-- The row of an expert's that an add is for, and what it is. -/
theorem tile_add (S : Sums W) {m : Nat} {a : W.E} {t : Thread k} {i : Nat} (h : W.AddAt m a t i) :
    i < (W.runs t).length ∧ W.Past t i ∧ ∃ e < 48, ∃ x < Nr e, W.place t i = Arith.spot Nr e x ∧ W.amount a = Arith.adds (Nr e) x ∧ ∃ u, W.H.ev a = .own t (t, i) 0 (.acc ⟨tileW k m, .rmw (.strong (.relaxed, .release) .gpu) (.atom (.alu (.add 32)) [W.amount a] 4) none u⟩) := by
  obtain ⟨hpc, rfl, j, y, he⟩ := h
  obtain ⟨rfl, x, a1, a2, a3, u, rfl, -⟩ := add_ev S he hpc
  obtain ⟨_, _, _, e, hr, -⟩ := own_pos he
  cases e
  have ha : W.amount a = Arith.adds (Nr (W.ρ t i 106400)) x := by unfold amount; rw [he]
  exact ⟨(List.getElem?_eq_some_iff.1 hr).1, past_of he, _, a2, x, a1, a3, ha, u, by rw [ha]; exact he⟩
/-- One event for a turn's add. -/
theorem add_one (S : Sums W) {m m' : Nat} {a a' : W.E} {t : Thread k} {i : Nat} (h : W.AddAt m a t i) (h' : W.AddAt m' a' t i) : a = a' := by
  obtain ⟨hpc, -, j, y, he⟩ := h
  obtain ⟨-, -, j', y', he'⟩ := h'
  obtain ⟨rfl, -, -, -, -, -, -, rc, hr, h1⟩ := add_ev S he hpc
  obtain ⟨rfl, -⟩ := add_ev S he' hpc
  exact own_one hr (by rw [h1]; rfl) he he'

/-- Two uses of a word by one launch, each for the GPU. -/
theorem tile_strong {a b : W.E} {t u : Thread k} {r r' : k.Th × Nat} {j j' : Nat} {fp : List Loc} {x y : Op Empty .thread} (ha : W.H.ev a = .own t r j (.acc ⟨fp, x⟩)) (hb : W.H.ev b = .own u r' j' (.acc ⟨fp, y⟩)) (hx : x.scope? = some .gpu) (hy : y.scope? = some .gpu) : W.H.MorallyStrong a b := by
  have dev : W.H.deviceOf a = W.H.deviceOf b := by unfold Exec.deviceOf; rw [Run.launchAt_own (X := W.X) ha, Run.launchAt_own (X := W.X) hb]
  refine .of_acc ha hb (.inr ⟨?_, ?_⟩) (by rintro v rfl; cases hx) (by rintro v rfl; cases hy)
  · simp [ScopeIncludes, scope?, acc?, ha, hx, dev]
  · simp [ScopeIncludes, scope?, acc?, hb, hy, dev]

/-- The address that the loader waits at. -/
theorem wait_val {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hpc : W.pc t i = 1342) (hm : W.ρ t i 9892 < 640) : (W.st t i).val (env k t) (.disp 1016 64 0) = some (C.buffer k.r k.r + (37632 + 4 * W.ρ t i 9892)) := by
  have N := W.nx (List.getElem?_eq_getElem hi)
  have hb := buf_at hi.le hp (by omega) (by rw [hpc]; decide)
  have v1 := rd_ok N.win N.lt32 N.on.2 (a := .disp 1016 64 0) (by rw [show (W.st t i).pc = 1342 from hpc]; exact line1342a)
  have e1 : (Term.disp (.binary (.add 64) (.binary (.add 64) (.var 1036) (.binary (.mulWide 32 false) (.binary (.sub 32) (.var 9892) (.binary (.mulLo 32) tileQuoT (.lit 640))) (.lit 4))) (.lit 37632)) 64 0).eval (W.ρ t i) = C.buffer k.r k.r + (37632 + 4 * W.ρ t i 9892) := by
    rw [show (0 : Int) = ((0 : Nat) : Int) from rfl, disp_eval]
    simp only [Term.eval, hb, op_mul]
    rw [over_eval hm, op_sub _ _ _ (by omega), op_wide32, op_add, op_add, Nat.zero_mul, Nat.zero_mod, Nat.sub_zero, Nat.mod_mod]
    exact wait_adr hm (W.set.buf_low W.set.gpu).1
  rwa [e1] at v1
/-- **What the wait at 1342 is**: of its task's tile, for 192. -/
theorem tile_wait {t : Thread k} {i j : Nat} {q : W.E} {fp : List Loc} {sm : Strength Rd} {c : Cond} {v : Val} (hq : W.H.ev q = .own t (t, i) j (.acc ⟨fp, .read sm (.wait c) v⟩)) (hpc : W.pc t i = 1342) (hm : W.ρ t i 9892 < 640) :
    fp = tileW k (W.ρ t i 9892) ∧ sm = .strong .acquire .gpu ∧ ∃ z, v = .num z ∧ z % 2 ^ 32 = 192 := by
  obtain ⟨i', n', rc, h, hr, hs⟩ := own_pos hq
  cases h
  have hi := (List.getElem?_eq_some_iff.1 hr).1
  have hp := past_of hq
  have hv := valid_of_ev hq (by simp) hr
  have N := W.nx hr
  have v1 := wait_val hi hp hpc hm
  have v2 := rd_ok N.win N.lt32 N.on.2 (a := .reg 1013) (by rw [show (W.st t i).pc = 1342 from hpc]; exact line1342b)
  have e2 : (Term.ternary (.madLo 32) tileQuoT (.lit 192) (.lit 192)).eval (W.ρ t i) = 192 := by simp only [Term.eval]; rw [over_eval hm]; rfl
  rw [e2] at v2
  have hby := W.set.bytes_buf t (q := k.r) (o := 37632 + 4 * W.ρ t i 9892) (w := 4) W.set.gpu (by unfold At.size; omega) (by decide) (by decide) (by omega)
  obtain ⟨told, pick, h⟩ := N.step_of ((congrArg line hpc).trans line1342) hv
  simp only [Instr.step] at h
  replace h := binds.1 h; obtain ⟨v', g1, h⟩ := h
  rw [v1] at g1; cases g1
  replace h := binds.1 h; obtain ⟨l, g2, h⟩ := h
  rw [hby] at g2; cases g2
  replace h := binds.1 h; obtain ⟨c', g3, h⟩ := h
  replace h := binds.1 h; obtain ⟨_, -, h⟩ := h
  obtain ⟨h5, -⟩ := Prod.mk.inj (Option.some.inj h)
  rw [← h5] at hs
  have hs' : fp = tileW k (W.ρ t i 9892) ∧ sm = .strong .acquire .gpu ∧ c = c' ∧ v = told.own 1 := by
    match j, n', hs with
    | 0, 0, hs => simp at hs
    | 0, n + 1, hs => simp at hs
    | 1, 0, hs => simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.bind_some, Option.some.injEq, Ev.acc.injEq] at hs; injection hs with q1 q2; injection q2 with _ q2 q3 q4; injection q3 with q3; exact ⟨q1.symm, q2.symm, q3.symm, q4.symm⟩
    | 1, n + 1, hs => simp at hs
    | j + 2, _, hs => simp at hs
  obtain ⟨q1, q2, q3, q4⟩ := hs'
  refine ⟨q1, q2, ?_⟩
  have hans := W.ha.blocks_answers hq rfl
  have hc : c.eval v = some true := by simpa [Op.answers] using hans
  rw [q3, q4] at hc
  rw [q4]
  obtain ⟨z, hz⟩ : ∃ z, told.own 1 = .num z := by
    unfold Cond.loop at g3
    obtain ⟨cb, -, g3⟩ := Option.bind_eq_some_iff.1 g3
    cases g3
    cases hz : told.own 1 <;> rw [hz] at hc <;> first | exact ⟨_, rfl⟩ | cases hc
  have v2' : (W.st t i).regs 1013 = some 192 := v2
  have hit : ∀ z, iter (env k t) (W.st t i) 1017 [(.setp .ne 32 false, 1018, [.reg 1017, .reg 1013])] z = some (((W.st t i).set 1017 z).set 1018 (AluOp.apply (.setp .ne 32 false) [z, 192])) := fun z => by
    have u1 : ∀ xs, (AluOp.setp .ne 32 false).unspec xs = none := fun _ => rfl
    simp only [iter, runBody, List.mapM_cons, List.mapM_nil, TState.val, TState.set, u1, AluOp.arity, guard, List.length_cons, List.length_nil, Option.bind_eq_bind, Option.bind_some, Option.pure_def, ite_true, show (1013 : Nat) ≠ 1017 by decide, ite_false, v2']; rfl
  refine ⟨z, hz, ?_⟩
  rw [hz, Cond.loop_iter g3 (by simp) z, hit, Option.bind_some] at hc
  have hc : AluOp.apply (.setp .ne 32 false) [z, 192] = 0 := by simpa [TState.set] using hc
  rw [op_ne] at hc
  by_contra h; rw [ite_eq_left (by omega)] at hc; cases hc

theorem loader_warp {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hpc : W.pc t i = 1342) : wp t = 4 := by
  have h2 := List.all_eq_true.1 (List.all_eq_true.1 loader_role (wp t) (List.mem_range.2 (W.wp_lt t))) (rk t) (List.mem_range.2 (rk_lt t))
  have h3 := role hi hp (by omega)
  rw [hpc] at h3; rw [h3] at h2; simpa using h2
theorem tile_fore {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hpc : W.pc t i = 1342) : W.Fore t i := by
  have hw := loader_warp hi hp hpc
  have := (W.way t).pot loader_fore hi.le (a := 0) (by rw [show (W.st t i).pc = 1342 from hpc]; decide) (by rw [show (W.st t i).pc = 1342 from hpc]; decide)
  simp only [weigh, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at this
  have h0 : ∀ i, cnt (W.st t) 1286 i = 0 → cnt (W.st t) 2392 i = 0 → cnt (W.st t) 3247 i = 0 → cnt (W.st t) 5774 i = 0 → cnt (W.st t) 6485 i = 0 → cntL (barLs 9) (W.st t) i = 0 := by
    intro i
    induction i with
    | zero => intros; rfl
    | succ i ih =>
      intro a1 a2 a3 a4 a5
      simp only [cnt] at a1 a2 a3 a4 a5
      have n1 : (W.st t i).pc ∉ barLs 9 := by
        simp only [barLs, List.mem_cons, List.not_mem_nil, or_false, not_or]
        refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> simp [h] at a1 a2 a3 a4 a5
      simp only [cntL, n1, ite_false]
      exact ih (by omega) (by omega) (by omega) (by omega) (by omega)
  unfold Fore
  rw [ite_eq_right (by omega), ite_eq_left (by omega)]
  exact ⟨h0 i (by omega) (by omega) (by omega) (by omega) (by omega), by rw [hpc]; decide⟩

/-- A chain of steps of an atomic word is one in time. -/
theorem hops_time {a q : W.E} (h : Relation.TransGen W.H.Hop a q) : W.H.InTime a q := Relation.TransGen.mono (fun _ _ h => .inr (.inl (.inr h.1.1))) _ _ h
theorem hops_base (S : Sums W) {m : Nat} {q a : W.E} {t : Thread k} {i j : Nat} {c : Cond} {v : Val} (hq : W.H.ev q = .own t (t, i) j (.acc ⟨tileW k m, .read (.strong .acquire .gpu) (.wait c) v⟩)) (ha : W.TileAdd m a) (h : Relation.TransGen W.H.Hop a q) : W.H.BasePath a q := by
  obtain ⟨u, iu, ha⟩ := ha
  obtain ⟨-, -, -, -, -, -, -, -, w, h1⟩ := tile_add S ha
  have hne : a ≠ q := by rintro rfl; rw [h1] at hq; cases hq
  exact (Exec.Sync.of_obs (.inl h) (by simp [Exec.rel, Exec.acc?, h1, Op.rel]) (Exec.heads_own hq rfl fun _ => rfl) (by simp [Exec.acq, Exec.acc?, hq, Op.acq]) (tile_strong h1 hq rfl rfl) hne).base (not_restrictedFence_acc h1) (not_restrictedFence_acc hq)

/-- An add is the launch's, at its tile's word. -/
theorem adds' (S : Sums W) {m : Nat} {a : W.E} (h : W.TileAdd m a) : W.Mine a ∧ W.H.fp a = tileFp k m ∧ ∃ (u : Thread k) (iu : Nat) (w : Val), W.H.ev a = .own u (u, iu) 0 (.acc ⟨tileW k m, .rmw (.strong (.relaxed, .release) .gpu) (.atom (.alu (.add 32)) [W.amount a] 4) none w⟩) := by
  obtain ⟨u, iu, h⟩ := h
  obtain ⟨-, -, -, -, -, -, -, -, w, h1⟩ := tile_add S h
  exact ⟨⟨u, by simp [Exec.thOf, h1]⟩, fp_word W.set.gpu h1, u, iu, w, h1⟩
theorem Ch_writes (S : Sums W) {m : Nat} {a : W.E} (h : W.TileAdd m a) : W.H.Writes a := by
  obtain ⟨-, -, u, iu, w, h1⟩ := adds' S h
  simp [Exec.Writes, Exec.acc?, h1, Op.writes]
/-- **Lines 895 to 961 clear a tile's words.** -/
theorem clear_rec {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) {v c o : Nat} {two : Bool} (hc : (W.pc t i, v, c, o, two) ∈ clears) :
    (W.runs t)[i] = ⟨[[.acc ⟨MegaMoeEightGpus.bytesOf k k.r (o + (if two then 8 else 4) * (W.ρ t i v % 2 ^ 32 % 640)) (if two then 8 else 4), .write .weak 0⟩]], []⟩ := by
  have h1 := List.all_eq_true.1 clear_lines8 _ hc
  simp only [Bool.and_eq_true, ble_dec, decide_eq_true_eq] at h1
  obtain ⟨h1, h3, h4⟩ := h1
  have N := W.nx (List.getElem?_eq_getElem hi)
  split at h1
  · rename_i w a hl
    rw [Nat.beq_eq] at h1
    subst h1
    obtain ⟨-, h2⟩ := clears_at hi hp hc (x := (a, bif two then 8 else 4)) (by rw [show line (W.pc t i) = _ from hl]; simp [gtaps])
    simp only at h2
    have hm := Nat.mod_lt (W.ρ t i v % 2 ^ 32) (show 0 < 640 by decide)
    have h5 : (if two then 8 else 4) ∣ 128 ∧ 0 < (if two then 8 else 4) ∧ o % (if two then 8 else 4) = 0 ∧ (if two then 8 else 4) ≤ 8 := by
      cases two <;> simp only [ite_true, Bool.false_eq_true, ite_false] <;> refine ⟨by decide, by decide, by omega, by decide⟩
    obtain ⟨h5, h6, h7, h8⟩ := h5
    have h9 : (bif two then 8 else 4) = (if two then 8 else 4) := by cases two <;> rfl
    rw [h9] at hl
    refine N.rec_st1 (y := 0) hl (by rw [h2, Nat.add_assoc]) (W.set.bytes_buf t W.set.gpu ?_ h6 h5 ?_) rfl
    · have := Nat.mul_le_mul h8 hm.le; unfold At.size; omega
    · rw [Nat.add_mul_mod_self_left]; exact h7
  · cases h1
theorem aft_clear {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hc : 785 ≤ W.pc t i ∧ W.pc t i < 1088) : W.Aft t i := by
  have hw : wp t < 4 := by
    have h2 := List.all_eq_true.1 clear_roles8 (W.pc t i - 785) (List.mem_range.2 (by omega))
    rw [show 785 + (W.pc t i - 785) = W.pc t i by omega, Nat.beq_eq] at h2
    have h1 := role hi hp (by omega)
    by_contra hc
    have h4 : 2 ^ 8 ≤ 2 ^ (2 * wp t + rk t) := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_lt_two_pow ((show roleAt (W.pc t i) < 2 ^ 8 by omega).trans_le h4)] at h1; cases h1
  have := (W.way t).pot clear_days hi.le (show W.pc t i < 6503 by omega) (a := 2) (by
    change tab _ (W.pc t i) = _
    simp [tab, ble_dec, blt_dec, show ¬W.pc t i < 531 by omega, show ¬W.pc t i < 785 by omega, hc.1, hc.2])
  simp only [weigh, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at this
  have key : ∀ i, cntL (barLs 1) (W.st t) i = cnt (W.st t) 530 i + cnt (W.st t) 784 i + cnt (W.st t) 3278 i + cnt (W.st t) 5803 i := fun i => by
    induction i with
    | zero => rfl
    | succ i ih =>
      simp only [barLs] at ih
      simp only [cntL, cnt, barLs, ih, List.mem_cons, List.not_mem_nil, or_false]
      by_cases h1 : (W.st t i).pc = 530
      · simp [h1]; omega
      by_cases h2 : (W.st t i).pc = 784
      · simp [h2]; omega
      by_cases h3 : (W.st t i).pc = 3278
      · simp [h3]; omega
      by_cases h4 : (W.st t i).pc = 5803 <;> simp [h1, h2, h3, h4]; omega
  exact .inl ⟨hw, by rw [key]; omega⟩
theorem clear_in {p : Nat} (h : p ∈ clears.map (·.1)) : 785 ≤ p ∧ p < 1088 ∧ ∃ v c o two, (p, v, c, o, two) ∈ clears := by
  obtain ⟨⟨p, v, c, o, two⟩, h1, rfl⟩ := List.mem_map.1 h
  have := (by decide : ∀ x ∈ clears, 785 ≤ x.1 ∧ x.1 < 1088) _ h1
  exact ⟨this.1, this.2, v, c, o, two, h1⟩
/-- As an event, -/
theorem clear_ev {t : Thread k} {i j : Nat} {z : W.E} {y : Ev Loc} (hz : W.H.ev z = .own t (t, i) j y) {v c o : Nat} {two : Bool} (hc : (W.pc t i, v, c, o, two) ∈ clears) :
    j = 0 ∧ y = .acc ⟨MegaMoeEightGpus.bytesOf k k.r (o + (if two then 8 else 4) * (W.ρ t i v % 2 ^ 32 % 640)) (if two then 8 else 4), .write .weak 0⟩ := by
  obtain ⟨i', n, rc, e, hr, hm⟩ := own_pos hz
  cases e
  have h2 := clear_rec (List.getElem?_eq_some_iff.1 hr).1 (past_of hz) hc
  rw [(List.getElem?_eq_some_iff.1 hr).2] at h2
  rw [h2] at hm
  generalize MegaMoeEightGpus.bytesOf k k.r (o + (if two then 8 else 4) * (W.ρ t i v % 2 ^ 32 % 640)) (if two then 8 else 4) = l at hm ⊢
  match j, n, hm with
  | 0, 0, hm => exact ⟨rfl, by simpa using hm.symm⟩
  | 0, n + 1, hm => simp at hm
  | j + 1, n, hm => simp at hm
/-- and of a tile's first word if it has a byte of that. -/
theorem clear_tile {t : Thread k} {i j : Nat} {z : W.E} {y : Ev Loc} (hz : W.H.ev z = .own t (t, i) j y) (hc : W.pc t i ∈ clears.map (·.1)) {m b : Nat} (hm : m < 640) (hb : b < 4) (hl : W.H.In z (buf k (37632 + 4 * m + b))) :
    y = .acc ⟨tileW k m, .write .weak 0⟩ := by
  obtain ⟨-, -, v, c, o, two, h1⟩ := clear_in hc
  obtain ⟨rfl, rfl⟩ := clear_ev hz h1
  have h2 := (by decide : ∀ x ∈ clears, x.2.2.2.1 = 37632 ∧ x.2.2.2.2 = false ∨ 4231936 ≤ x.2.2.2.1) _ h1
  have h3 : W.H.fp z = _ := fp_word W.set.gpu hz
  have hl : _ ∈ W.H.fp z := hl
  rw [h3] at hl
  obtain ⟨b', hb', e'⟩ := mem_word.1 hl
  have e' := (Front.Loc.heap.inj (Prod.mk.inj e').2).2
  change o = 37632 ∧ two = false ∨ 4231936 ≤ o at h2
  rcases h2 with ⟨rfl, rfl⟩ | h2
  · simp only [Bool.false_eq_true, ite_false] at e' hb' ⊢
    rw [show W.ρ t i v % 2 ^ 32 % 640 = m by omega]
  · omega

/-- **The adds that have reached a wait for the word make what it finds.** -/
theorem tile_sum (S : Sums W) (O : Opened W) {m : Nat} (hm : m < 640) {q : W.E} {t : Thread k} {i j : Nat} {c : Cond} {z : Nat} (hq : W.H.ev q = .own t (t, i) j (.acc ⟨tileW k m, .read (.strong .acquire .gpu) (.wait c) (.num z)⟩)) (hf : W.Fore t i) :
    ∃ A : Finset W.E, (∀ a ∈ A, W.TileAdd m a ∧ Relation.TransGen W.H.Hop a q) ∧ z = (∑ a ∈ A, W.amount a) % 2 ^ 32 := by
  have mq : W.Mine q := ⟨t, by simp [Exec.thOf, hq]⟩
  have fq : W.H.fp q = tileFp k m := fp_word W.set.gpu hq
  have adds : ∀ {a}, W.TileAdd m a → _ := fun {a} h => adds' S h
  have strong : ∀ {a e}, W.TileAdd m a → (e = q ∨ W.TileAdd m e ∧ Relation.TransGen W.H.Hop e q) → W.H.MorallyStrong a e := fun {a e} h he => by
    obtain ⟨-, -, u, iu, w, h1⟩ := adds h
    rcases he with rfl | ⟨h', -⟩
    · exact tile_strong h1 hq rfl rfl
    · obtain ⟨-, -, u', iu', w', h2⟩ := adds h'
      exact tile_strong h1 h2 rfl rfl
  have from_ : ∀ {w l e}, (e = q ∨ W.TileAdd m e ∧ Relation.TransGen W.H.Hop e q) → W.H.rf w l e → W.TileAdd m w ∨ LeavesNone W.H w l ∧ ∀ a, W.TileAdd m a → W.H.co w a := fun {w l e} he hrf => by
    have me : W.Mine e := by
      rcases he with rfl | ⟨h, -⟩
      · exact mq
      · exact (adds h).1
    have fe : W.H.fp e = tileFp k m := by
      rcases he with rfl | ⟨h, -⟩
      · exact fq
      · exact (adds h).2.1
    obtain ⟨g1, -, g3, g4⟩ := W.ha.wf.rf_wf w l e hrf
    obtain ⟨b, hb, rfl⟩ := mem_word.1 (show l ∈ tileFp k m by rw [← fe]; exact g4)
    have hrf : W.H.rf w (buf k (37632 + 4 * m + b + 0)) e := hrf
    have ho : ¬MegaMoeEightGpus.Shared (37632 + 4 * m + b + 0) := Run.private_ (.inr (.inr (.inr (by omega))))
    rcases stands_old (uses_all W) (O.zeros (37632 + 4 * m + b) (by omega) (.inr (.inr (by omega)))) (by decide) ho me hrf with mw | ⟨h1, h2⟩
    · left
      obtain ⟨u, iu, j', x, L, hpc⟩ := tile_writer mw g1 (lo := 37632) (hi := 40192) (p := 776) (by simp [tileTabs]) (o := 37632 + 4 * m + b) (by omega) g3
      rcases hpc with hpc | hpc
      · have h0 : W.AddAt (W.place u iu / 192) w u iu := ⟨hpc, rfl, _, _, L.ev⟩
        obtain ⟨-, f, -⟩ := adds' S ⟨u, iu, h0⟩
        have : (none, .heap k.r (37632 + 4 * m + b)) ∈ tileFp k (W.place u iu / 192) := by rw [← f]; exact g3
        obtain ⟨b', hb', e'⟩ := mem_word.1 this
        simp only [Prod.mk.injEq, Front.Loc.heap.injEq, true_and] at e'
        exact ⟨u, iu, hpc, by omega, _, _, L.ev⟩
      · -- a clearing comes after it
        exfalso
        have hz := L.ev
        have g3' : W.H.In w (buf k (37632 + 4 * m + b)) := g3
        rw [clear_tile hz hpc hm hb g3'] at hz
        have c1 : W.H.tcgen05 w = false := by simp [Exec.tcgen05, hz]
        have c2 : W.H.proxy w = .generic := proxy_own hz (by simp)
        have h1 := grid_cross (uses_all W) O.begins hq L.ev hf (aft_clear L.lt L.past ⟨(clear_in hpc).1, (clear_in hpc).2.1⟩) (by simp [Exec.tcgen05, hq]) c1
        have h3 : W.H.BasePath e w := by
          rcases he with rfl | ⟨h, h'⟩
          · exact h1
          · exact (hops_base S hq h h').trans h1
        have pe : W.H.proxy e = .generic := by
          rcases he with rfl | ⟨h, -⟩
          · exact proxy_own hq (by simp)
          · obtain ⟨-, -, u', iu', w', h2⟩ := adds h
            exact proxy_own h2 (by simp)
        exact W.ha.not_cause_rf hrf (W.ha.base_cause h3 pe c2 (by
          obtain ⟨u', r', j', b', he'⟩ : ∃ (u' : Thread k) (r' : k.Th × Nat) (j' : Nat) (b' : Access Loc Empty .thread), W.H.ev e = .own u' r' j' (.acc b') := by
            rcases he with rfl | ⟨h, -⟩
            · exact ⟨_, _, _, _, hq⟩
            · obtain ⟨-, -, u', iu', w', h2⟩ := adds h
              exact ⟨_, _, _, _, h2⟩
          rw [W.X.address_word W.set.gpu W.set.gpu (by decide) W.set.number he' fe, W.X.address_word W.set.gpu W.set.gpu (by decide) W.set.number hz (fp_word W.set.gpu hz)]))
    · right
      exact ⟨fun i hi => h1.2.2 i hi, fun a ha => h2 a (adds ha).1 (Ch_writes S ha) (by
        show _ ∈ W.H.fp a; rw [(adds ha).2.1]; exact mem_word.2 ⟨b, hb, rfl⟩)⟩
  have Ch : Chain W.H (tileFp k m) (fun a => W.TileAdd m a ∧ Relation.TransGen W.H.Hop a q) (fun e => e = q ∨ W.TileAdd m e ∧ Relation.TransGen W.H.Hop e q) (fun a n => (n + W.amount a) % 2 ^ 32) := {
    ne := word_ne (by decide)
    bits := fun l hl => by obtain ⟨b, -, rfl⟩ := mem_word.1 hl; rw [space_global]; rfl
    reads := fun {e} h => by
      rcases h with rfl | ⟨h, -⟩
      · exact ⟨by simp [Exec.Reads, Exec.acc?, hq, Op.reads], fq⟩
      · obtain ⟨-, f, u, iu, w, h1⟩ := adds h
        exact ⟨by simp [Exec.Reads, Exec.acc?, h1, Op.reads], f⟩
    upds := fun {a} ⟨h, h'⟩ => by
      obtain ⟨-, f, u, iu, w, h1⟩ := adds h
      refine ⟨.inr ⟨h, h'⟩, by simp [Exec.Writes, Exec.acc?, h1, Op.writes], not_init_own h1, fun n hn => ⟨by rw [word_length]; exact Nat.mod_lt _ (by decide), ?_⟩⟩
      have hw : w = .num n := by simpa [Exec.rv, Exec.acc?, h1, Op.rv?, Op.mapR] using hn
      rw [hw] at h1
      simp only [Exec.wv, h1, Exec.acc?, Op.mapR, Upd.eval, AtomOp.apply, op_add]; simp
    strong := fun ⟨h, _⟩ he => strong h he
    source := fun {w l e} he hrf => (from_ he hrf).imp (fun hA => by
      have hop : W.H.Hop w e := ⟨W.ha.readsFrom hrf (strong hA he).atomic fun v l' hv => .inr ((from_ he hv).imp (fun h => (strong h he).atomic) (·.2 w hA)), strong hA he⟩
      exact ⟨hA, he.elim (fun h => h ▸ .single hop) fun h => .head hop h.2⟩) (And.imp_right fun h a ha => h a ha.1) }
  obtain ⟨A, n, h1, h2, h3⟩ := Ch.count W.ha W.X.fin (amt := W.amount) (m := 2 ^ 32) (fun _ => rfl) (.inl rfl)
  have h4 : W.H.rv q = .num z := by simp [Exec.rv, Exec.acc?, hq, Op.rv?]
  rw [h4] at h1; cases h1
  exact ⟨A, fun a ha => ⟨(h2 a ha).1.1, (h2 a ha).2⟩, h3⟩

/-- A task of an expert's first product is of a tile that there is, and says how many rows it has. -/
theorem task_rows (S : Sums W) {c n b r : Nat} (h0 : W.Posted c n 0 1) (h4 : W.Posted c n 4 b) (h5 : W.Posted c n 5 r) : ∃ e < 48, ∃ m < Arith.blk (rowsFor k C e), b = Arith.off (rowsFor k C) e + m ∧ r = Arith.tall (rowsFor k C e) m := by
  obtain ⟨e, h1⟩ := word_all h0 (x' := 1) (by decide)
  obtain ⟨m, h2⟩ := word_all h0 (x' := 2) (by decide)
  obtain ⟨a1, a2, a3, a4⟩ := post_words S h0 (.inl rfl) h1 h2 h4 h5
  exact ⟨e, a1, m, a2, a3, a4⟩

/-- The kind of the round's task is 1 where a loader waits at 1342. -/
theorem loader_kind {t : Thread k} {i n : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hpc : W.pc t i = 1342) (hn : W.rnd t i = n + 1) : W.Posted t.1 n 0 1 ∧ W.Posted t.1 n 4 (W.ρ t i 9892) ∧ W.Posted t.1 n 5 (W.ρ t i 10404) := by
  obtain ⟨n', a1, a2, a3, a4⟩ := la_told hi hp (by omega)
  obtain rfl : n = n' := by omega
  have hx := (W.way t).passed1 (i := i) (p := 1342) (q := 1337) (r := 1012) (u := 1350) hi.le hpc (by decide) line1337.2.2 (by decide) line1337.1 line1337.2.1 (by decide)
  simp only [Term.eval, op_ne] at hx
  have hx := ite01 hx
  have h32 : W.ρ t i 9884 < 2 ^ 32 := by
    obtain ⟨_, _, -, -, -, -, -, -, T, tm, -, -, h⟩ := a2
    rw [h]; exact Nat.mod_lt _ (by decide)
  have : W.ρ t i 9884 = 1 := by omega
  exact ⟨this ▸ a2, a3, a4⟩

/-- **Whoever has waited for a tile of rows has heard the add of each of its rows**, and those adds are before its wait in time. -/
theorem rows_heard_in (S : Sums W) (O : Opened W) {t : Thread k} {i n b r x j0 : Nat} {q : W.E} {fp : List Loc} {sm : Strength Rd} {c : Cond} {v : Val} (hq : W.H.ev q = .own t (t, i) j0 (.acc ⟨fp, .read sm (.wait c) v⟩)) (hpc : W.pc t i = 1342) (hn : W.rnd t i = n + 1) (hb : W.Posted t.1 n 4 b) (hr : W.Posted t.1 n 5 r) (hx : x < r) :
    ∃ (u : Thread k) (iu : Nat) (a : W.E) (y : Access Loc Empty .thread), W.pc u iu = 776 ∧ W.place u iu = 192 * b + x ∧ W.H.ev a = .own u (u, iu) 0 (.acc y) ∧ W.H.tcgen05 a = false ∧ W.H.BasePath a q ∧ W.H.InTime a q := by
  classical
  obtain ⟨_, _, rc, e, hrc, -⟩ := own_pos hq
  cases e
  have hi := (List.getElem?_eq_some_iff.1 hrc).1
  have hp := past_of hq
  obtain ⟨h0, h4, h5⟩ := loader_kind hi hp hpc hn
  have hb' := word_one h4 hb
  obtain ⟨e, he, m, hmb, hbm, hrm⟩ := task_rows S h0 hb hr
  have h640 : b < 640 := by
    have h1 : Arith.off Nr (e + 1) = _ := Arith.off_succ _
    have := W.off_low (show e + 1 ≤ 48 from he); omega
  obtain ⟨rfl, rfl, z, rfl, hz⟩ := tile_wait hq hpc (by rw [hb']; exact h640)
  rw [hb'] at hq
  obtain ⟨A, hA, hsum⟩ := tile_sum S O h640 hq (tile_fore hi hp hpc)
  -- a tile's add is of one of its rows
  have row : ∀ a ∈ A, ∃ u iu, W.AddAt b a u iu ∧ ∃ x' < Arith.tall (Nr e) m, W.place u iu = Arith.spot Nr e (m * Arith.per (Nr e) + x') ∧ W.amount a = Arith.adds (Nr e) (m * Arith.per (Nr e) + x') ∧ W.place u iu % 192 = x' := fun a ha => by
    obtain ⟨u, iu, h1⟩ := (hA a ha).1
    obtain ⟨-, -, e', he', x', hx', g1, g2, -⟩ := tile_add S h1
    obtain ⟨s1, s2⟩ := Arith.spot_is (N := Nr) hx'
    have h2 := h1.2.1
    rw [g1, s1, hbm] at h2
    obtain ⟨r1, r2⟩ := Arith.row_in hx'
    obtain ⟨rfl, h3⟩ := Arith.block_one r1 hmb h2
    have h5 := Nat.div_add_mod' x' (Arith.per (Nr e'))
    rw [h3] at h5 r2
    exact ⟨u, iu, h1, x' % Arith.per (Nr e'), r2, by rw [h5]; exact g1, by rw [h5]; exact g2, by rw [g1, s2]⟩
  let f : W.E → Nat := fun a => if h : ∃ u iu, W.AddAt b a u iu then W.place h.choose h.choose_spec.choose % 192 else 0
  have hfx : ∀ a ∈ A, ∃ u iu, W.AddAt b a u iu ∧ f a < Arith.tall (Nr e) m ∧ W.place u iu = Arith.spot Nr e (m * Arith.per (Nr e) + f a) ∧ W.amount a = Arith.adds (Nr e) (m * Arith.per (Nr e) + f a) := fun a ha => by
    obtain ⟨u, iu, h1, x', g1, g2, g3, g4⟩ := row a ha
    have hex : ∃ u iu, W.AddAt b a u iu := ⟨u, iu, h1⟩
    have h2 := hex.choose_spec.choose_spec
    have same : hex.choose = u ∧ hex.choose_spec.choose = iu := by
      obtain ⟨-, -, j1, y1, e1⟩ := h1
      obtain ⟨-, -, j2, y2, e2⟩ := h2
      rw [e1] at e2; cases e2; exact ⟨rfl, rfl⟩
    have h3 : f a = x' := by
      show (if h : ∃ u iu, W.AddAt b a u iu then W.place h.choose h.choose_spec.choose % 192 else 0) = x'
      rw [dite_eq_left hex, same.2]
      rw [show hex.choose = u from same.1]; exact g4
    exact ⟨u, iu, h1, by rw [h3]; exact g1, by rw [h3]; exact g2, by rw [h3]; exact g3⟩
  have inj : ∀ a ∈ A, ∀ a' ∈ A, f a = f a' → a = a' := fun a ha a' ha' h => by
    obtain ⟨u, iu, h1, -, g2, -⟩ := hfx a ha
    obtain ⟨u', iu', h1', -, g2', -⟩ := hfx a' ha'
    obtain ⟨l1, p1, -⟩ := tile_add S h1
    obtain ⟨l2, p2, -⟩ := tile_add S h1'
    obtain ⟨c1, c2⟩ := place_once S l1 l2 p1 p2 ⟨by rw [h1.1]; decide, by rw [h1.1]; decide⟩ ⟨by rw [h1'.1]; decide, by rw [h1'.1]; decide⟩ (by rw [g2, g2', h])
    obtain ⟨rfl, rfl⟩ := lone_one c1 (p := 776) (K := 765) (by decide) l1 l2 p1 p2 h1.1 h1'.1 c2
    exact add_one S h1 h1'
  have hJ : A.image f = Finset.range (Arith.tall (Nr e) m) := by
    refine Arith.adds_all (fun y hy => ?_) ?_
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hy
      obtain ⟨-, -, -, g, -⟩ := hfx a ha
      exact Finset.mem_range.2 g
    · have h1 : ∑ a ∈ A, Arith.adds (Nr e) (m * Arith.per (Nr e) + f a) = ∑ a ∈ A, W.amount a := Finset.sum_congr rfl fun a ha => by obtain ⟨-, -, -, -, -, g⟩ := hfx a ha; exact g.symm
      rw [Finset.sum_image fun a ha a' ha' h => inj a ha a' ha' h, h1]
      have := Nat.mod_le (∑ a ∈ A, W.amount a) (2 ^ 32)
      omega
  obtain ⟨a, ha, hax⟩ := Finset.mem_image.1 (hJ ▸ Finset.mem_range.2 (hrm ▸ hx) : x ∈ A.image f)
  obtain ⟨u, iu, h1, g1, g2, -⟩ := hfx a ha
  obtain ⟨-, -, -, -, -, -, -, -, w, h2⟩ := tile_add S h1
  refine ⟨u, iu, a, _, h1.1, ?_, h2, by simp [Exec.tcgen05, h2], hops_base S hq (hA a ha).1 (hA a ha).2, hops_time (hA a ha).2⟩
  have := Nat.div_add_mod (W.place u iu) 192
  have h3 : W.place u iu % 192 = x := by
    rw [g2, (Arith.spot_is (N := Nr) (Arith.row_of g1).1).2, (Arith.row_of g1).2.2, hax]
  rw [h1.2.1, h3] at this; omega
theorem rows_heard (S : Sums W) (O : Opened W) {t : Thread k} {i n b r x j0 : Nat} {q : W.E} {fp : List Loc} {sm : Strength Rd} {c : Cond} {v : Val} (hq : W.H.ev q = .own t (t, i) j0 (.acc ⟨fp, .read sm (.wait c) v⟩)) (hpc : W.pc t i = 1342) (hn : W.rnd t i = n + 1) (hb : W.Posted t.1 n 4 b) (hr : W.Posted t.1 n 5 r) (hx : x < r) :
    ∃ (u : Thread k) (iu : Nat) (a : W.E) (y : Access Loc Empty .thread), W.pc u iu = 776 ∧ W.place u iu = 192 * b + x ∧ W.H.ev a = .own u (u, iu) 0 (.acc y) ∧ W.H.tcgen05 a = false ∧ W.H.BasePath a q :=
  let ⟨u, iu, a, y, h1, h2, h3, h4, h5, _⟩ := rows_heard_in S O hq hpc hn hb hr hx
  ⟨u, iu, a, y, h1, h2, h3, h4, h5⟩
end World
end Lachesis.MegaMoeEightGpus
