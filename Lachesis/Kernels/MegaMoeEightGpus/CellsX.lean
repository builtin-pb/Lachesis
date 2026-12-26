import Kernels.MegaMoeEightGpus.CellsW

/-! # What a line of the matrix unit does to the cells -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C} {t u : Thread k} {i δ : Nat} {rc : Rec}

/-- The word of a multiply for a task of `h` rows, of an expert (FP4) or of the shared one (FP8). -/
def instV (b : Bool) (h : Nat) : Nat := AluOp.apply (.pack 16) [if b then 640 else 0, ((h + 15) % 2 ^ 32 % 2 ^ 16 % 2 ^ 16 / 4 &&& 124) ||| 4224]
/-- **The instruction's word**, wherever the unit is instructed: by whether the matrix is an expert's, and by the task's rows. -/
theorem inst_is {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : within [(1974, 2094), (2150, 2377)] (W.pc t i) = true) : W.ρ t i 17292 = instV (decide (W.ρ t i 16908 % 2 ^ 32 < 3)) (W.ρ t i 16972) := by
  have T := W.way t
  have hl : W.pc t i < tlen := by simp only [within, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq] at hp; have : tlen = 6503 := rfl; omega
  obtain ⟨j, h1, h2, h3⟩ := T.since_dom inst_dom.1 hi.le hp hl
  have hj : j < (W.runs t).length := by omega
  have far : ∀ m, j ≤ m → m < i → (W.st t m).pc ≠ 2109 := fun m a b h => by
    rcases Nat.eq_or_lt_of_le a with rfl | a
    · rw [show (W.st t j).pc = 2149 from h2] at h; cases h
    · have := h3 m a b.le; rw [h] at this; revert this; decide
  have e1 : W.ρ t i 16972 = W.ρ t j 16972 := T.hold_ans (K := 2109) (k := 0) (by decide) (by decide) h1.le hi.le far
  have e0 : W.ρ t i 16908 = W.ρ t j 16908 := T.hold_ans (K := 2101) (k := 0) (by decide) (by decide) h1.le hi.le fun m a b h => by
    rcases Nat.eq_or_lt_of_le a with rfl | a
    · rw [show (W.st t j).pc = 2149 from h2] at h; cases h
    · have := h3 m a b.le; rw [h] at this; revert this; decide
  have e2 : W.ρ t i 17292 = W.ρ t (j + 1) 17292 := T.hold_ans (K := 2149) (k := 0) (by decide) (by decide) h1 hi.le fun m a b h => by
    have := h3 m (by omega) b.le; rw [h] at this; revert this; decide
  have N := (W.way t).nx hj
  have hpc : W.pc t (j + 1) = 2150 := by
    rcases T.goes hj with h | ⟨h, -⟩
    · have := T.pc_in (i := j + 1) (by omega); omega
    · rw [show (W.st t j).pc = 2149 from h2, inst_line] at h; exact List.mem_singleton.1 h
  have e3 : W.ρ t (j + 1) 17292 = (Term.ternary .selp (.binary (.pack 16) (.lit 640) minesT) (.binary (.pack 16) (.lit 0) othersT) mineT).eval (W.ρ t (j + 1)) :=
    T.gave_raw (q := 2149) (i := j + 1) (by omega) hpc (by decide) inst_first.2.2.2.2 (by decide) inst_raw (by decide)
  have e4 := T.still' (i := j + 1) (q := 2149) (t := .ternary .selp (.binary (.pack 16) (.lit 640) minesT) (.binary (.pack 16) (.lit 0) othersT) mineT) (by omega) hpc (by decide) inst_first.2.2.2.2 (by decide) (by decide)
  rw [show j + 1 - (2150 - 2149) = j by omega] at e4
  have h2 : W.pc t j = 2149 := h2
  obtain ⟨m, m1, m2, m3, m4⟩ := since2094 (W := W) (t := t) hj.le (by rw [h2]; decide) (h2.symm ▸ (by decide : 2149 < tlen))
  obtain ⟨b4, b6⟩ := blanks (W := W) (t := t) (i := m) (by omega) m2
  rw [← m3] at b4; rw [← m4] at b6
  rw [e2, e3, e0, e1]; refine e4.trans ?_
  simp only [othersT, minesT, mineT, Term.eval, op_sel, op_lt, with_rows b4 b6]
  unfold instV
  by_cases hk : W.ρ t j 16908 % 2 ^ 32 < 3
  · rw [decide_eq_true hk, ite_eq_left (show W.ρ t j 16908 % 2 ^ 32 < 3 % 2 ^ 32 by omega)]; rfl
  · rw [decide_eq_false hk, ite_eq_right (show ¬W.ρ t j 16908 % 2 ^ 32 < 3 % 2 ^ 32 by omega)]; rfl

/-- The products of a turn: the line, which of the turn's two steps, and which quarter of the step's 128 columns. -/
def mulL : List (Nat × Nat × Nat) := [(2223, 0, 0), (2230, 0, 1), (2236, 0, 2), (2242, 0, 3), (2321, 1, 0), (2327, 1, 1), (2333, 1, 2), (2339, 1, 3)]
def mmaLs : List Nat := [2223, 2230, 2236, 2242, 2321, 2327, 2333, 2339]
theorem mul_lines : (∀ x ∈ mulL, x.1 ∈ mmaLs ∧ (x.1, x.2.1) ∈ takeL ∧ x.2.1 < 2 ∧ x.2.2 < 4) ∧ ∀ p ∈ mmaLs, ∃ δ j, (p, δ, j) ∈ mulL := by
  refine ⟨by decide, ?_⟩
  have key : ∀ p ∈ mmaLs, ∃ x ∈ mulL, x.1 = p := by decide
  intro p hp
  obtain ⟨⟨_, δ, j⟩, h, rfl⟩ := key p hp
  exact ⟨δ, j, h⟩
/-- What a multiply's word says: as many columns as the task has rows, up to a multiple of 16; its scales are byte `j` of their words. -/
def wordOk (b : Bool) (h j v : Nat) : Bool := match IDesc.scaled v with
  | some (q, code, ia, ib) => Nat.beq q.atype (bif b then 5 else 0) && Nat.beq q.btype 0 && !q.transA && !q.transB && Nat.beq q.m 256 && !q.sat && Nat.beq q.dtype 1 && Nat.beq code 1 && Nat.beq ia j && Nat.beq ib j && Nat.beq q.n (r16 h)
  | none => false
theorem mul_words : (mulL.all fun (p, _, j) => match line p with
  | (none, .mma kd _ o _ aT _ i ms (some ((sa, oa), (sb, ob))) _) => decide (kd = .mxf8f6f4) && Nat.beq o 0 && aT.isNone && ms.isEmpty && Nat.beq oa 0 && Nat.beq ob 0 && within [(1974, 2094), (2150, 2377)] p &&
      ((rd (bankAt p) sa).any fun t => sameT (strip t) (.lit 392)) && ((rd (bankAt p) sb).any fun t => sameT (strip t) (.lit 384)) &&
      (rd (bankAt p) i).any fun t => only 17292 t && [true, false].all fun b => (List.range 192).all fun h => wordOk b (h + 1) j (t.eval fun _ => instV b (h + 1))
  | _ => false) = true := by decide +kernel
/-- The first product of a round's step begins anew only in the round's first step. -/
theorem en2223 : (match line 2223 with | (none, .mma _ _ _ _ _ _ _ _ _ en) => (rd (bankAt 2223) en).any fun t => sameT (strip t) (.binary (.setp .ne 32 false) (.ternary .selp (.lit 1) (.lit 0) (.binary (.setp .ne 32 false) (.var 129441) (.lit 0))) (.lit 0)) | _ => false) = true := by decide +kernel
/-- Who comes to the lines of the matrix unit's work. -/
theorem mat_role : (takeL.all fun (p, _) => Nat.ble 2110 p && Nat.blt p 2377 && (List.range 16).all fun w => (List.range 2).all fun r => !(roleAt p).testBit (2 * w + r) || (Nat.beq w 6 && Nat.beq r 0)) = true := by decide +kernel

/-- **A unit of a product**, of side `h`, in round `n` with `m` columns: its two reads of scales, its write, and besides at most a read of what it adds to, if `ad`. -/
structure ProdU (k : Job) (c n m : Nat) (ad : Prop) (U : List (Access Loc Nat .unit)) : Prop where
  a : ∃ A v, (⟨A, .read .weak (.feed .tmem) v⟩ : Access Loc Nat .unit) ∈ U ∧ ∀ l, l ∈ A ↔ ∃ a ∈ scA, l = k.own (.cell c (a / 2 ^ 16) (a % 2 ^ 16))
  b : ∃ B v, (⟨B, .read .weak (.feed .tmem) v⟩ : Access Loc Nat .unit) ∈ U ∧ ∀ l, l ∈ B ↔ ∃ a ∈ scB m, l = k.own (.cell c (a / 2 ^ 16) (a % 2 ^ 16))
  w : ∃ D v, (⟨D, .write .weak v⟩ : Access Loc Nat .unit) ∈ U ∧ ∀ l, l ∈ D ↔ AccOf k c n m l
  all : ∀ b0 ∈ U, (∀ l ∈ b0.fp, NoCell k l) ∨ (∃ A v, b0 = ⟨A, .read .weak (.feed .tmem) v⟩ ∧ ∀ l ∈ A, ∃ a ∈ scA ++ scB m, l = k.own (.cell c (a / 2 ^ 16) (a % 2 ^ 16))) ∨
    (∃ D v, b0 = ⟨D, .write .weak v⟩ ∧ ∀ l, l ∈ D ↔ AccOf k c n m l) ∨ ad ∧ ∃ D v, b0 = ⟨D, .read .weak (.feed .acc) v⟩ ∧ ∀ l, l ∈ D ↔ AccOf k c n m l

/-- What a multiply's operands say, together. -/
theorem mma_is {s : State} {a x b i en sa sb : Src Nat} {va vx vb vi ve j h : Nat} {f : Bool} {X : Mma} (h1 : s.val (env k t) a = some va) (h2 : s.val (env k t) x = some vx) (h3 : s.val (env k t) b = some vb) (h4 : s.val (env k t) i = some vi) (h5 : s.val (env k t) en = some ve)
    (h6 : s.val (env k t) sa = some 392) (h7 : s.val (env k t) sb = some 384) (ha : va = 0 ∨ va = 192) (hi : wordOk f h j vi = true) (hX : (env k t).mmaOf s .mxf8f6f4 a 0 x none b i [] (some ((sa, 0), (sb, 0))) en = some X) : X = mmaX (if f then 5 else 0) va vx vb (r16 h) 1 j j (ve != 0) := by
  unfold wordOk at hi
  split at hi
  swap
  · cases hi
  rename_i q code ia ib hq
  obtain ⟨dt, at', bt, tA, tB, n, m, sat⟩ := q
  simp only [Bool.and_eq_true, Nat.beq_eq, Bool.not_eq_true'] at hi
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hat, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := hi
  have e0 : tmemAt va 0 0 = va := by unfold tmemAt; rcases ha with rfl | rfl <;> decide
  have hX' : (env k t).mmaOf s .mxf8f6f4 a 0 x none b i [] (some ((sa, 0), (sb, 0))) en = some (mmaX (if f then 5 else 0) va vx vb (r16 h) 1 ib ib (ve != 0)) := by
    unfold Env.mmaOf
    refine bind_eq h2 (bind_eq h4 ?_)
    simp only [hq, h1, h3, h5, h6, h7, e0, show tmemAt 392 0 0 = 392 by decide, show tmemAt 384 0 0 = 384 by decide, Option.bind_eq_bind, Option.bind_some, Option.pure_def, List.mapM_nil]
    cases f <;> (simp only [Bool.cond_true, Bool.cond_false] at hat; subst hat; rfl)
  exact Option.some.inj (hX.symm.trans hX')

namespace World
/-- Who is at such a line. -/
theorem mat_at (hi : i < (W.runs t).length) (hp : W.Past t i) (hx : (W.pc t i, δ) ∈ takeL) : 2110 ≤ W.pc t i ∧ W.pc t i < 2377 ∧ wp t = 6 ∧ rk t = 0 := by
  have h := List.all_eq_true.1 mat_role _ hx
  simp only [Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq] at h
  obtain ⟨⟨h1, h2⟩, h4⟩ := h
  have h5 := List.all_eq_true.1 (List.all_eq_true.1 h4 (wp t) (List.mem_range.2 (W.wp_lt t))) (rk t) (List.mem_range.2 (rk_lt t))
  rw [role hi hp ⟨by omega, by omega⟩, Bool.not_true, Bool.false_or, Bool.and_eq_true, Nat.beq_eq, Nat.beq_eq] at h5
  exact ⟨h1, h2, h5.1, h5.2⟩

/-- **What a multiply asks for**: in round `n` for `h` rows of a task of kind `kd`, quarter `j` of a step's columns. -/
theorem mma_set (TN : Sums W) (hr : (W.runs t)[i]? = some rc) (hp : W.Past t i) (hv : Valid (env k t) (W.st t i) rc (W.st t (i + 1))) {j : Nat} (hx : (W.pc t i, δ, j) ∈ mulL) :
    wp t = 6 ∧ rk t = 0 ∧ ∃ (n h vx vb kd : Nat) (acc : Bool) (y b i' en : Src Nat) (sc : Option ((Src Nat × Nat) × (Src Nat × Nat))) (a : Src Nat),
      rnd W t i = n + 1 ∧ W.Posted t.1 n 5 h ∧ 1 ≤ h ∧ h ≤ 192 ∧ h = W.ρ t i 16972 ∧ W.Posted t.1 n 0 kd ∧ kd ≠ 0 ∧
      line (W.pc t i) = (none, .mma .mxf8f6f4 a 0 y none b i' [] sc en) ∧ (W.st t i).val (env k t) y = some vx ∧ (W.st t i).val (env k t) b = some vb ∧ (∃ te, rd (bankAt (W.pc t i)) en = some te ∧ acc = (te.eval (W.ρ t i) != 0)) ∧
      (env k t).mmaOf (W.st t i) .mxf8f6f4 a 0 y none b i' [] sc en = some (mmaX (if kd < 3 then 5 else 0) (192 * (n % 2)) vx vb (r16 h) 1 j j acc) := by
  have hi := (List.getElem?_eq_some_iff.1 hr).1
  have N := W.nx hr
  obtain ⟨hx1, hx2, -, -⟩ := mul_lines.1 _ hx
  have hx2 : (W.pc t i, δ) ∈ takeL := hx2
  obtain ⟨h1, h2, hw, hrk⟩ := mat_at hi hp hx2
  obtain ⟨n, m1, m2, m3, m4, m5, m6, m7⟩ := mat_rows TN hw hrk hi.le hp ⟨h1, h2⟩
  have hhalf := mat_half hw hrk hi.le ⟨h1, h2⟩ m1
  have h3 := List.all_eq_true.1 mul_words _ hx
  simp only at h3
  split at h3
  swap
  · cases h3
  rename_i kd' a o1 y aT b ii ms sa oa sb ob en hln
  simp only [Bool.and_eq_true, decide_eq_true_eq, Nat.beq_eq, Option.isNone_iff_eq_none, List.isEmpty_iff] at h3
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, hreg⟩, hs1⟩, hs2⟩, hs3⟩ := h3
  have hln' : line (W.st t i).pc = _ := hln
  refine ⟨hw, hrk, n, W.ρ t i 16972, ?_⟩
  obtain ⟨ts, s1, s2⟩ := (Option.any_eq_true _ _).1 hs1
  obtain ⟨tr, r1, r2⟩ := (Option.any_eq_true _ _).1 hs2
  obtain ⟨ti, i1, i2⟩ := (Option.any_eq_true _ _).1 hs3
  have hd := List.all_eq_true.1 prods_ok _ hx2
  simp only [hln] at hd
  obtain ⟨ta, a1, a3⟩ := (Option.any_eq_true _ _).1 hd
  have hva : ta.eval (W.ρ t i) = 192 * (n % 2) := by
    rw [← strip_eval, sameT_eq a3]
    simp only [Term.eval, op_mul, op_and, Nat.and_one_is_mod]
    rw [show W.ρ t i 129187 % 2 = n % 2 by omega]
    rcases Nat.mod_two_eq_zero_or_one n with e | e <;> simp [e]
  have hword := inst_is hi hreg
  have hW : wordOk (decide (W.ρ t i 16908 < 3)) (W.ρ t i 16972) j (ti.eval (W.ρ t i)) = true := by
    rw [Bool.and_eq_true] at i2
    have h5 := List.all_eq_true.1 (List.all_eq_true.1 i2.2 (decide (W.ρ t i 16908 < 3)) (by cases decide (W.ρ t i 16908 < 3) <;> simp)) (W.ρ t i 16972 - 1) (List.mem_range.2 (by omega))
    rw [show W.ρ t i 16972 - 1 + 1 = W.ρ t i 16972 by omega] at h5
    rw [only_eval i2.1, hword, Nat.mod_eq_of_lt m7]; exact h5
  obtain ⟨tx, -, y1⟩ := N.reads hln' y (by simp [Instr.srcs])
  obtain ⟨tb, -, b1⟩ := N.reads hln' b (by simp [Instr.srcs])
  obtain ⟨te, e1, hen⟩ := N.reads hln' en (by simp [Instr.srcs])
  have lit : ∀ {q : Src Nat} {tm : Term} {m : Nat}, rd (bankAt (W.pc t i)) q = some tm → sameT (strip tm) (.lit m) = true → (W.st t i).val (env k t) q = some m := fun h1 h2 => by
    rw [rd_ok N.win N.lt32 N.on.2 h1, ← strip_eval, sameT_eq h2]; rfl
  obtain ⟨X, -, -, -, -, -, g1, -⟩ := N.rec_mma hln' hv
  have hX := mma_is ((rd_ok N.win N.lt32 N.on.2 a1).trans (congrArg some hva)) y1 b1 (rd_ok N.win N.lt32 N.on.2 i1) hen (lit s1 s2) (lit r1 r2) (by omega) hW g1
  have hk : (if decide (W.ρ t i 16908 < 3) then 5 else 0 : Nat) = if W.ρ t i 16908 < 3 then 5 else 0 := by by_cases h : W.ρ t i 16908 < 3 <;> simp [h]
  rw [hk] at hX
  subst hX
  exact ⟨tx.eval (W.ρ t i), tb.eval (W.ρ t i), W.ρ t i 16908, _, y, b, ii, en, _, a, m1, m2, m3, m4, rfl, m5, m6, hln, y1, b1, ⟨te, e1, rfl⟩, g1⟩

/-- **What a multiply asks for**, and its record: in round `n` for `h` rows, quarter `j` of a step's columns. -/
theorem mma_at (TN : Sums W) (hr : (W.runs t)[i]? = some rc) (hp : W.Past t i) (hv : Valid (env k t) (W.st t i) rc (W.st t (i + 1))) {j : Nat} (hx : (W.pc t i, δ, j) ∈ mulL) :
    wp t = 6 ∧ rk t = 0 ∧ ∃ (n h vx vb kd : Nat) (acc : Bool) (ss : List (Lachesis.Side Loc)) (rs : Nat → List (List Loc × AsyncOperand)) (ds : Nat → List Loc) (v : Nat → Nat) (u : Nat → Nat → Val) (y b i' en : Src Nat) (sc : Option ((Src Nat × Nat) × (Src Nat × Nat))) (a : Src Nat),
      rnd W t i = n + 1 ∧ W.Posted t.1 n 5 h ∧ 1 ≤ h ∧ h ≤ 192 ∧ h = W.ρ t i 16972 ∧ W.Posted t.1 n 0 kd ∧ kd ≠ 0 ∧ (env k t).sides = some ss ∧ ss.length = 2 ∧
      line (W.pc t i) = (none, .mma .mxf8f6f4 a 0 y none b i' [] sc en) ∧ (W.st t i).val (env k t) y = some vx ∧ (W.st t i).val (env k t) b = some vb ∧ (∃ te, rd (bankAt (W.pc t i)) en = some te ∧ acc = (te.eval (W.ρ t i) != 0)) ∧
      let X := mmaX (if kd < 3 then 5 else 0) (192 * (n % 2)) vx vb (r16 h) 1 j j acc
      (∀ q < 2, (env k t).mmaReads X ss q = some (rs q) ∧ ∃ c, ss[q]? = some c ∧ (env k t).mmaCells X c.tm 2 q = some (ds q)) ∧
      rc = ⟨[(List.range 2).map fun _ => .issue (.mma (192 * (n % 2)) (256, r16 h))], (List.range 2).map fun q => (rs q).zipIdx.map (fun ((fp, op), j) => ⟨fp, .read .weak (.feed op) (u q j)⟩) ++ if (ds q).isEmpty then [] else [⟨ds q, .write .weak (v q)⟩]⟩ := by
  obtain ⟨hw, hrk, n, h, vx, vb, kd, acc, y, b, ii, en, sc, a, m1, m2, m3, m4, m5, m6, m7, hln, y1, b1, hen, gX⟩ := mma_set TN hr hp hv hx
  obtain ⟨X, ss, rs, ds, v1, u1, g1, g2, g3, g0⟩ := (W.nx hr).rec_mma (show line (W.st t i).pc = _ from hln) hv
  obtain rfl := Option.some.inj (gX.symm.trans g1)
  have hlen := (side_of W.set g2).1
  rw [hlen] at g0 g3
  exact ⟨hw, hrk, n, h, vx, vb, kd, acc, ss, rs, ds, v1, u1, y, b, ii, en, sc, a, m1, m2, m3, m4, m5, m6, m7, g2, hlen, hln, y1, b1, hen, g3, g0⟩

/-- **What a multiply does to the cells.** -/
theorem prod_at (TN : Sums W) (hr : (W.runs t)[i]? = some rc) (hp : W.Past t i) (hv : Valid (env k t) (W.st t i) rc (W.st t (i + 1))) (hx : W.pc t i ∈ mmaLs) :
    wp t = 6 ∧ rk t = 0 ∧ ∃ (n r : Nat) (U : Nat → List (Access Loc Nat .unit)), rnd W t i = n + 1 ∧ W.Posted t.1 n 5 r ∧ 1 ≤ r ∧ r ≤ 192 ∧ (∃ kd, W.Posted t.1 n 0 kd ∧ kd ≠ 0) ∧ rc = ⟨[(List.range 2).map fun _ => .issue (.mma (192 * (n % 2)) (256, r16 r))], (List.range 2).map U⟩ ∧
      ∀ h < 2, ProdU k (ld t.1 + h) n (r16 r) (W.pc t i = 2223 → W.ρ t i 129441 ≠ 0) (U h) := by
  obtain ⟨δ, j, hx⟩ := mul_lines.2 _ hx
  obtain ⟨hw, hrk, n, r, vx, vb, kd, acc, ss, rs, ds, v1, u1, y, b, ii, en, sc, a, m1, m2, m3, m4, -, m5, m6, g2, hlen, hln, -, -, ⟨te, e1, e2⟩, g3, g0⟩ := mma_at TN hr hp hv hx
  have h192 : r16 r ≤ 192 := by unfold r16; omega
  refine ⟨hw, hrk, n, r, _, m1, m2, m3, m4, ⟨kd, m5, m6⟩, g0, fun h hh => ?_⟩
  obtain ⟨q1, c, q2, q3⟩ := g3 h hh
  obtain ⟨c', A, B, k1, k2, k3, k4, k5, k6, k7⟩ := mma_reads W.set g2 h192 hh q1
  obtain rfl := Option.some.inj (q2.symm.trans k1)
  have hD := mma_cells W.set k2 rfl h192 q3
  have mem : ∀ {p : List Loc × AsyncOperand}, p ∈ rs h → ∃ v, (⟨p.1, .read .weak (.feed p.2) v⟩ : Access Loc Nat .unit) ∈ (rs h).zipIdx.map (fun ((fp, op), j) => (⟨fp, .read .weak (.feed op) (u1 h j)⟩ : Access Loc Nat .unit)) := fun {p} hp => by
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hp
    exact ⟨u1 h j, List.mem_map.2 ⟨(p, j), List.mem_zipIdx_iff_getElem?.2 hj, rfl⟩⟩
  have hne : (ds h).isEmpty = false := by
    have := (hD (k.own (.cell (ld t.1 + h) 0 (192 * (n % 2) + 0)))).2 ⟨0, by decide, 0, by unfold r16; omega, rfl⟩
    cases hds : ds h with
    | nil => rw [hds] at this; cases this
    | cons => rfl
  obtain ⟨vA, hA⟩ := mem k3
  obtain ⟨vB, hB⟩ := mem k4
  refine ⟨⟨A, vA, List.mem_append_left _ hA, k5⟩, ⟨B, vB, List.mem_append_left _ hB, k6⟩, ⟨ds h, v1 h, List.mem_append_right _ (by rw [hne]; exact List.mem_singleton_self _), hD⟩, fun b0 hb0 => ?_⟩
  rcases List.mem_append.1 hb0 with hb0 | hb0
  · obtain ⟨⟨⟨fp, op⟩, j'⟩, h7, rfl⟩ := List.mem_map.1 hb0
    rcases k7 _ (List.fst_mem_of_mem_zipIdx h7) with h8 | h8 | h8 | ⟨h8, h9, h10⟩
    · exact .inl h8
    · cases h8; exact .inr (.inl ⟨_, _, rfl, fun l hl => by obtain ⟨a, ha, e⟩ := (k5 l).1 hl; exact ⟨a, List.mem_append_left _ ha, e⟩⟩)
    · cases h8; exact .inr (.inl ⟨_, _, rfl, fun l hl => by obtain ⟨a, ha, e⟩ := (k6 l).1 hl; exact ⟨a, List.mem_append_right _ ha, e⟩⟩)
    · refine .inr (.inr (.inr ⟨fun hpc => ?_, fp, _, by simp only at h9; rw [h9], fun l => mma_cells W.set k2 rfl h192 h10 l⟩))
      have h11 := en2223
      rw [← hpc, hln] at h11
      obtain ⟨te', e3, e4⟩ := (Option.any_eq_true _ _).1 h11
      rw [e1] at e3; cases e3
      rw [e2, bne_iff_ne] at h8
      rw [← strip_eval, sameT_eq e4] at h8
      simp only [Term.eval, op_ne, op_sel] at h8
      intro h0; rw [h0] at h8; simp at h8
  · rw [hne] at hb0
    rw [List.mem_singleton.1 hb0]
    exact .inr (.inr (.inl ⟨_, _, rfl, hD⟩))
end World
end Lachesis.MegaMoeEightGpus
