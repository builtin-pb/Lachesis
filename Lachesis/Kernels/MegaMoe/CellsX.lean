import Kernels.MegaMoe.CellsW
import Kernels.MegaMoe.LoadG

/-! # What a line of the matrix unit does to the cells -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C} {N : Nat → Nat} {t u : Thread k} {i δ : Nat} {rc : Rec}

theorem mma_acc {s : State} {a x b i en sa sb : Src Nat} {ve : Nat} {X : Mma} (h5 : s.val (env k d t) en = some ve) (hX : (env k d t).mmaOf s .mxf8f6f4 a 0 x none b i [] (some ((sa, 0), (sb, 0))) en = some X) : X.accumulate = (ve != 0) := by
  unfold Env.mmaOf at hX
  simp only [h5, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.bind_eq_some_iff, Option.some.injEq] at hX
  casesm* _ ∧ _, ∃ _, _
  subst_vars; rfl

/-- The first product of a round's step begins anew only in the round's first step. -/
theorem en2177 : (match line 2177 with | (none, .mma _ _ _ _ _ _ _ _ _ en) => (rd (bankAt 2177) en).any fun t => sameT (strip t) (.binary (.setp .ne 32 false) (.ternary .selp (.lit 1) (.lit 0) (.binary (.setp .ne 32 false) (.var 132002) (.lit 0))) (.lit 0)) | _ => false) = true := by decide +kernel
def mmaLs : List Nat := [2177, 2184, 2190, 2196, 2275, 2281, 2287, 2293]
theorem mma_shape : (mmaLs.all fun p => takeL.any (fun x => Nat.beq x.1 p) && match line p with | (none, .mma kd _ o _ aT _ _ ms (some ((_, oa), (_, ob))) _) => decide (kd = .mxf8f6f4) && Nat.beq o 0 && aT.isNone && ms.isEmpty && Nat.beq oa 0 && Nat.beq ob 0 | _ => false) = true := by decide +kernel

/-- Who comes to the lines of the matrix unit's work, and where in its loop. -/
theorem mat_role : (takeL.all fun (p, _) => Nat.ble 24 p && within mmX.D p && decide (tab mmX.lK p = some 0) && (List.range 16).all fun w => (List.range 2).all fun r => !(roleAt p).testBit (2 * w + r) || (Nat.beq w 6 && Nat.beq r 0)) = true := by decide +kernel

/-- **A unit of a product**, of side `h`, in round `n` with `m` columns: its two reads of scales, its write, and besides at most a read of what it adds to, if `ad`. -/
structure ProdU (c n m : Nat) (ad : Prop) (U : List (Access Loc Nat .unit)) : Prop where
  a : ∃ A v, (⟨A, .read .weak (.feed .tmem) v⟩ : Access Loc Nat .unit) ∈ U ∧ ∀ l, l ∈ A ↔ ∃ a ∈ scA, l = .cell c (a / 2 ^ 16) (a % 2 ^ 16)
  b : ∃ B v, (⟨B, .read .weak (.feed .tmem) v⟩ : Access Loc Nat .unit) ∈ U ∧ ∀ l, l ∈ B ↔ ∃ a ∈ scB m, l = .cell c (a / 2 ^ 16) (a % 2 ^ 16)
  w : ∃ D v, (⟨D, .write .weak v⟩ : Access Loc Nat .unit) ∈ U ∧ ∀ l, l ∈ D ↔ AccOf c n m l
  all : ∀ b0 ∈ U, (∀ l ∈ b0.fp, NoCell l) ∨ (∃ A v, b0 = ⟨A, .read .weak (.feed .tmem) v⟩ ∧ ∀ l ∈ A, ∃ a ∈ scA ++ scB m, l = .cell c (a / 2 ^ 16) (a % 2 ^ 16)) ∨
    (∃ D v, b0 = ⟨D, .write .weak v⟩ ∧ ∀ l, l ∈ D ↔ AccOf c n m l) ∨ ad ∧ ∃ D v, b0 = ⟨D, .read .weak (.feed .acc) v⟩ ∧ ∀ l, l ∈ D ↔ AccOf c n m l

namespace World
/-- Who is at such a line, and the round's half. -/
theorem mat_at (hi : i < (W.runs t).length) (hp : W.Past t i) (hx : (W.pc t i, δ) ∈ takeL) : 24 ≤ W.pc t i ∧ wp t = 6 ∧ rk t = 0 ∧ (lp t).K = 2066 ∧ ∃ n, rnd W t i = n + 1 ∧ W.ρ t i 131745 % 4 = n % 4 := by
  have h := List.all_eq_true.1 mat_role _ hx
  simp only [Bool.and_eq_true, ble_dec, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  have h5 := List.all_eq_true.1 (List.all_eq_true.1 h4 (wp t) (List.mem_range.2 (W.wp_lt t))) (rk t) (List.mem_range.2 (rk_lt t))
  rw [role hi hp h1, Bool.not_true, Bool.false_or, Bool.and_eq_true, Nat.beq_eq, Nat.beq_eq] at h5
  have hl : (lp t).K = 2066 := by unfold lp lpOf; rw [h5.1, h5.2]; rfl
  obtain ⟨n, h6, h7⟩ := grown mmX_ok grow_mm h2 h3 ((W.way t).pc_lt hi) hi.le rfl
  refine ⟨h1, h5.1, h5.2, hl, n, ?_, h7⟩
  unfold rnd; rw [hl]; change (cnt (W.st t) 2066 i : Int) = _ at h6; omega

theorem prod_at (TN : Totals W N) (hr : (W.runs t)[i]? = some rc) (hp : W.Past t i) (hv : Valid (env k d t) (W.st t i) rc (W.st t (i + 1))) (hx : W.pc t i ∈ mmaLs) :
    wp t = 6 ∧ rk t = 0 ∧ ∃ (n r : Nat) (U : Nat → List (Access Loc Nat .unit)), rnd W t i = n + 1 ∧ Posted W t.1 n 5 r ∧ 1 ≤ r ∧ r ≤ 240 ∧ rc = ⟨[(List.range 2).map fun _ => .issue (.mma (240 * (n % 2)) (256, r16 r))], (List.range 2).map U⟩ ∧
      ∀ h < 2, ProdU (ld t.1 + h) n (r16 r) (W.pc t i = 2177 → W.ρ t i 132002 ≠ 0) (U h) := by
  have hi := (List.getElem?_eq_some_iff.1 hr).1
  have N := W.nx hr
  have h0 := List.all_eq_true.1 mma_shape _ hx
  rw [Bool.and_eq_true] at h0
  obtain ⟨⟨p, δ⟩, hx1, hx2⟩ := List.any_eq_true.1 h0.1
  rw [Nat.beq_eq] at hx2
  obtain rfl : p = W.pc t i := hx2
  have h1 := h0.2
  split at h1
  swap
  · cases h1
  rename_i kd a o1 y aT b ii ms sa oa sb ob en hln
  simp only [Bool.and_eq_true, decide_eq_true_eq, Nat.beq_eq, Option.isNone_iff_eq_none, List.isEmpty_iff] at h1
  obtain ⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := h1
  have hln' : line (W.st t i).pc = _ := hln
  have h24 : 24 ≤ W.pc t i ∧ 2136 ≤ W.pc t i ∧ W.pc t i < 2331 := (by decide : ∀ p ∈ mmaLs, 24 ≤ p ∧ 2136 ≤ p ∧ p < 2331) _ hx
  obtain ⟨n, m1, m2, m3, m4⟩ := take_rows TN hi hp (by omega)
  obtain ⟨-, hw, hrk, -, n', m1', m5⟩ := mat_at hi hp hx1
  obtain rfl : n = n' := by omega
  refine ⟨hw, hrk, n, W.ρ t i 16708, ?_⟩
  -- the operands
  have hu := List.all_eq_true.1 units_ok _ (List.mem_range.2 N.lt)
  change unitOk (W.pc t i) = true at hu
  unfold unitOk at hu
  rw [hln] at hu
  simp only [Bool.and_eq_true, Option.any_eq_true] at hu
  obtain ⟨⟨⟨⟨-, ta, a1, a2⟩, -⟩, -⟩, ti, i1, i2⟩ := hu.1
  obtain ⟨⟨-, ts, s1, s2⟩, tr, r1, r2⟩ := hu.2
  have hd := List.all_eq_true.1 prods_ok _ hx1
  simp only [hln] at hd
  obtain ⟨ta', a1', a3⟩ := (Option.any_eq_true _ _).1 hd
  rw [a1] at a1'; cases a1'
  have hva : ta.eval (W.ρ t i) = 240 * (n % 2) := by
    rw [← strip_eval, sameT_eq a3]
    simp only [Term.eval, op_mul, op_and, Nat.and_one_is_mod]
    rw [show W.ρ t i 131745 % 2 = n % 2 by omega]
    rcases Nat.mod_two_eq_zero_or_one n with e | e <;> simp [e]
  have hok := List.all_eq_true.1 takes_ok _ hx1
  unfold takeOk at hok
  simp only [hln, Bool.and_eq_true, Option.any_eq_true] at hok
  obtain ⟨-, -, ti', i1', i3⟩ := hok
  rw [i1] at i1'; cases i1'
  have hinst := List.all_eq_true.1 i3.2 (W.ρ t i 16708 - 1) (List.mem_range.2 (by omega))
  rw [show W.ρ t i 16708 - 1 + 1 = W.ρ t i 16708 by omega, ← only_eval i3.1] at hinst
  have hinst' : isInst (ti.eval (W.ρ t i)) = true := by
    have := List.all_eq_true.1 i2.2 (W.ρ t i 16708 - 1) (List.mem_range.2 (by omega))
    rw [show W.ρ t i 16708 - 1 + 1 = W.ρ t i 16708 by omega] at this
    rw [only_eval i2.1]; exact this
  have vi := rd_ok N.win N.lt32 N.on.2 i1
  obtain ⟨ty, -, y1⟩ := N.reads hln' y (by simp [Instr.srcs])
  obtain ⟨tb, -, b1⟩ := N.reads hln' b (by simp [Instr.srcs])
  obtain ⟨te, e1, hen⟩ := N.reads hln' en (by simp [Instr.srcs])
  have lit : ∀ {q : Src Nat} {tm : Term} {m : Nat}, rd (bankAt (W.pc t i)) q = some tm → sameT (strip tm) (.lit m) = true → (W.st t i).val (env k d t) q = some m := fun h1 h2 => by
    rw [rd_ok N.win N.lt32 N.on.2 h1, ← strip_eval, sameT_eq h2]; rfl
  obtain ⟨X, ss, rs, ds, v1, u1, g1, g2, g3, g0⟩ := N.rec_mma hln' hv
  obtain ⟨z, hz1, hz2⟩ := mma_n vi g1
  rw [hz1, Option.any_some, Nat.beq_eq] at hinst
  have hacc := mma_acc hen g1
  obtain ⟨n1, ia, ib, acc, g4, rfl⟩ := mma_is W.set (rd_ok N.win N.lt32 N.on.2 a1) y1 b1 vi hen (lit s1 s2) (lit r1 r2) (by rw [hva]; have := Nat.mod_lt n (show 0 < 2 by decide); omega) hinst' g1
  have hn1 : n1 = r16 (W.ρ t i 16708) := hz2.trans hinst
  have hlen := (side_of W.set g2).1
  rw [hlen] at g0 g3
  refine ⟨_, m1, m2, m3, m4, by rw [g0, ← hn1, ← hva]; rfl, fun h hh => ?_⟩
  obtain ⟨q1, c, q2, q3⟩ := g3 h hh
  obtain ⟨c', A, B, k1, k2, k3, k4, k5, k6, k7⟩ := mma_reads W.set g2 g4 hh q1
  obtain rfl := Option.some.inj (q2.symm.trans k1)
  have hD := mma_cells W.set k2 hva g4 q3
  have mem : ∀ {p : List Loc × AsyncOperand}, p ∈ rs h → ∃ v, (⟨p.1, .read .weak (.feed p.2) v⟩ : Access Loc Nat .unit) ∈ (rs h).zipIdx.map (fun ((fp, op), j) => (⟨fp, .read .weak (.feed op) (u1 h j)⟩ : Access Loc Nat .unit)) := fun {p} hp => by
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hp
    exact ⟨u1 h j, List.mem_map.2 ⟨(p, j), List.mem_zipIdx_iff_getElem?.2 hj, rfl⟩⟩
  have hne : (ds h).isEmpty = false := by
    have := (hD (.cell (ld t.1 + h) 0 (240 * (n % 2) + 0))).2 ⟨0, by decide, 0, by rw [hn1]; unfold r16; omega, rfl⟩
    cases hds : ds h with
    | nil => rw [hds] at this; cases this
    | cons => rfl
  rw [hn1] at hD k6
  obtain ⟨vA, hA⟩ := mem k3
  obtain ⟨vB, hB⟩ := mem k4
  refine ⟨⟨A, vA, List.mem_append_left _ hA, k5⟩, ⟨B, vB, List.mem_append_left _ hB, k6⟩, ⟨ds h, v1 h, List.mem_append_right _ (by rw [hne]; exact List.mem_singleton_self _), hD⟩, fun b0 hb0 => ?_⟩
  rcases List.mem_append.1 hb0 with hb0 | hb0
  · obtain ⟨⟨⟨fp, op⟩, j⟩, h7, rfl⟩ := List.mem_map.1 hb0
    rcases k7 _ (List.fst_mem_of_mem_zipIdx h7) with h8 | h8 | h8 | ⟨h8, h9, h10⟩
    · exact .inl h8
    · cases h8; exact .inr (.inl ⟨_, _, rfl, fun l hl => by obtain ⟨a, ha, e⟩ := (k5 l).1 hl; exact ⟨a, List.mem_append_left _ ha, e⟩⟩)
    · cases h8; exact .inr (.inl ⟨_, _, rfl, fun l hl => by obtain ⟨a, ha, e⟩ := (k6 l).1 hl; exact ⟨a, List.mem_append_right _ ha, e⟩⟩)
    · refine .inr (.inr (.inr ⟨fun hpc => ?_, fp, _, by simp only at h9; rw [h9], fun l => by rw [← hn1]; exact mma_cells W.set k2 hva g4 h10 l⟩))
      have h11 := en2177
      rw [← hpc, hln] at h11
      obtain ⟨te', e2, e3⟩ := (Option.any_eq_true _ _).1 h11
      rw [e1] at e2; cases e2
      have h12 : te.eval (W.ρ t i) ≠ 0 := by
        change acc = _ at hacc
        rw [h8] at hacc; simpa using hacc.symm
      rw [← strip_eval, sameT_eq e3] at h12
      simp only [Term.eval, op_ne, op_sel] at h12
      intro h0; rw [h0] at h12; simp at h12
  · rw [hne] at hb0
    rw [List.mem_singleton.1 hb0]
    exact .inr (.inr (.inl ⟨_, _, rfl, hD⟩))
end World
end Lachesis.MegaMoe
