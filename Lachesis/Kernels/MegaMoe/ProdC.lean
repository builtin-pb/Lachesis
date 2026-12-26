import Kernels.MegaMoe.ProdB
import Kernels.MegaMoe.LoadK
import Kernels.MegaMoe.OwnRec

/-! # The record of a product, with its numbers -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World Numerics

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C} {N : Nat → Nat} {t : Thread k} {i δ j : Nat} {rc : Rec}

/-- A product's record: for each block that it spans the reads, and one write of the numbers that the arithmetic makes of them. -/
theorem Nx.rec_mul {e : Env Nat Loc} {ρ : Valuation} {s s' : State} {r : Rec} (N : Nx e ρ s r s') {kd : MmaKind} {a : Src Nat} {o : Nat} {a1 : Src Nat} {aT : Option Nat} {b i : Src Nat} {ms : List (Src Nat)} {sc : Option ((Src Nat × Nat) × (Src Nat × Nat))} {en : Src Nat} (hl : line s.pc = (none, .mma kd a o a1 aT b i ms sc en)) (hv : Valid e s r s') :
    ∃ (x : Mma) (ss : List (Lachesis.Side Loc)) (f : List Nat → List Nat → (a b : { xs : List Nat // xs.length = x.kind.k }) → Nat → Option Nat) (u : Nat → Nat → Val), e.mmaOf s kd a o a1 aT b i ms sc en = some x ∧ e.sides = some ss ∧ x.arith e.arch = some f ∧ r.own = [r.unit.map fun _ => .issue (.mma x.d (x.m, x.n))] ∧ r.unit.length = ss.length ∧
      ∀ h < ss.length, ∃ (rs : List (List Loc × AsyncOperand)) (ds : List Loc) (c : Lachesis.Side Loc) (g : Nat → Nat), e.mmaReads x ss h = some rs ∧ ss[h]? = some c ∧ e.mmaCells x c.tm ss.length h = some ds ∧
        r.unit[h]? = some (rs.zipIdx.map (fun ((fp, op), j) => (⟨fp, .read .weak (.feed op) (u h j)⟩ : Access Loc Nat .unit)) ++ if ds.isEmpty then [] else [⟨ds, .write .weak (((x.outs f ((List.range rs.length).map (u h)) ss.length h).zipIdx.map fun (e, i) => e.getD (g i) % 2 ^ 32).foldr (fun w acc => w + 2 ^ 32 * acc) 0)⟩]) := by
  obtain ⟨told, pick, h⟩ := N.step_of hl hv
  simp only [Instr.step] at h
  replace h := bind_iff.1 h; obtain ⟨x, h1, h⟩ := h
  replace h := bind_iff.1 h; obtain ⟨ss, h2, h⟩ := h
  replace h := bind_iff.1 h; obtain ⟨_, -, h⟩ := h
  replace h := bind_iff.1 h; obtain ⟨f, hf, h⟩ := h
  replace h := bind_iff.1 h; obtain ⟨us, h3, h⟩ := h
  have h := (Prod.mk.inj (Option.some.inj h)).1
  subst h
  obtain ⟨hlen, hget⟩ := Front.mapM_getElem? h3
  rw [List.length_range] at hlen
  refine ⟨x, ss, f, told.unit, h1, h2, hf, rfl, hlen, fun j hj => ?_⟩
  have := (hget j).trans (List.getElem?_eq_getElem (show j < us.length by omega))
  rw [List.getElem?_range hj, Option.bind_some] at this
  replace this := bind_iff.1 this; obtain ⟨rs, h4, this⟩ := this
  replace this := bind_iff.1 this; obtain ⟨c, h5, this⟩ := this
  replace this := bind_iff.1 this; obtain ⟨ds, h6, this⟩ := this
  exact ⟨rs, ds, c, fun i => pick.num (Nat.pair j i), h4, h5, h6, (List.getElem?_eq_getElem (show j < us.length by omega)).trans this.symm⟩

/-- **A product's unit in block `c0 + h`**: what it reads, and that each number of its write is the arithmetic's. -/
def MulU (c0 h s j n m : Nat) (acc : Bool) (U : List (Access Loc Nat .unit)) : Prop :=
  ∃ (rs : List (List Loc × AsyncOperand)) (u : Nat → Val) (D : List Loc) (V : Nat), Reads c0 (c0 + h) s j (240 * (n % 2)) m acc rs ∧ (∀ R < 128, ∀ M < 2 * m, D[2 * m * R + M]? = some (.cell (c0 + h) R (240 * (n % 2) + M))) ∧ (∀ l ∈ D, ∃ x y, l = .cell (c0 + h) x y) ∧
    U = rs.zipIdx.map (fun ((fp, op), j) => (⟨fp, .read .weak (.feed op) (u j)⟩ : Access Loc Nat .unit)) ++ [⟨D, .write .weak V⟩] ∧
    ∀ {R M : Nat}, R < 128 → M < 2 * m → ∀ {xs ys : Nat → Nat} {c wa wb r : Nat}, (∀ i < 32, (u 0).part 8 (32 * R + i) = some (xs i)) → (∀ i < 32, (u (1 + M / m)).part 8 (32 * (M % m) + i) = some (ys i)) →
      (if acc then (u 3).part 32 (2 * m * R + M) else some 0) = some c → (u (3 + acc.toNat)).part 32 R = some wa → (u (4 + acc.toNat)).part 32 (R / 32 * (2 * m) + M) = some wb → c < 2 ^ 32 →
      dot core blackwell [bits wa (8 * j) 8] [bits wb (8 * j) 8] ⟨(List.range 32).map xs, operand_length⟩ ⟨(List.range 32).map ys, operand_length⟩ c = some r → (Val.num V).part 32 (2 * m * R + M) = some r

theorem mma_ids {s : State} {a x b i en sa sb : Src Nat} {vi : Nat} {X : Mma} {z : IDesc × Nat × Nat × Nat} (h4 : s.val (env k d t) i = some vi) (hz : IDesc.scaled vi = some z) (hX : (env k d t).mmaOf s .mxf8f6f4 a 0 x none b i [] (some ((sa, 0), (sb, 0))) en = some X) : ∃ p q, X.scales = some ⟨p, q, z.2.1, z.2.2.1, z.2.2.2⟩ := by
  obtain ⟨q, code, ia, ib⟩ := z
  unfold Env.mmaOf at hX
  simp only [h4, hz, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.bind_eq_some_iff, Option.some.injEq] at hX
  casesm* _ ∧ _, ∃ _, _
  subst_vars
  exact ⟨_, _, rfl⟩

namespace World
/-- **A product of the matrix unit**: its round `n` and step `q`, the task's rows `r`, and its units; only a round's first product begins from zero. -/
theorem mul_at (TN : Totals W N) (hr : (W.runs t)[i]? = some rc) (hp : W.Past t i) (hv : Valid (env k d t) (W.st t i) rc (W.st t (i + 1))) (hx : (W.pc t i, δ, j) ∈ mulL) :
    wp t = 6 ∧ rk t = 0 ∧ ∃ n q r, rnd W t i = n + 1 ∧ stp W t i = 16 * n + q + 1 ∧ q < 16 ∧ q % 2 = δ ∧ Posted W t.1 n 5 r ∧ 1 ≤ r ∧ r ≤ 240 ∧ rc.unit.length = 2 ∧ rc.own = [rc.unit.map fun _ => .issue (.mma (240 * (n % 2)) (256, r16 r))] ∧
      ∀ h < 2, ∃ U, rc.unit[h]? = some U ∧ MulU (ld t.1) h ((16 * n + q) % 5) j n (r16 r / 2) (decide (4 * q + j ≠ 0)) U := by
  have hi := (List.getElem?_eq_some_iff.1 hr).1
  have N := W.nx hr
  obtain ⟨hpm, hx1, hδ, hj⟩ := mul_lines.1 _ hx
  simp only at hpm hx1 hδ hj
  obtain ⟨h24, hw, hrk, -, n, m1, m5⟩ := mat_at hi hp hx1
  obtain ⟨g, s1, s2, s3, s4⟩ := take_step TN hx1 hi hp hw hrk
  have hin : ∃ a b, (a, b, 132001, δ + 1) ∈ inL ∧ a ≤ W.pc t i ∧ W.pc t i < b ∧ 2077 ≤ W.pc t i ∧ W.pc t i < 2331 := by
    have key : ∀ x ∈ mulL, ∃ y ∈ inL, y.2.2.1 = 132001 ∧ y.2.2.2 = x.2.1 + 1 ∧ y.1 ≤ x.1 ∧ x.1 < y.2.1 ∧ 2077 ≤ x.1 ∧ x.1 < 2331 := by decide
    obtain ⟨⟨a, b, _, _⟩, h1, rfl, rfl, h2⟩ := key _ hx
    exact ⟨a, b, h1, h2⟩
  obtain ⟨a, b, h1, h2, h3, h4, h5⟩ := hin
  obtain ⟨n', n1, n2, n3, -, n4, -⟩ := step_in hi hp h1 h2 h3
  obtain rfl : n = n' := by omega
  obtain ⟨n5, n6⟩ := n4 rfl
  obtain ⟨n', c1, c2, c3, c4⟩ := take_rows TN hi hp ⟨h4, h5⟩
  obtain rfl : n = n' := by omega
  refine ⟨hw, hrk, n, W.ρ t i 132001 + δ, W.ρ t i 16708, m1, by omega, by omega, by omega, c2, c3, c4, ?_⟩
  -- the operands
  have hok := List.all_eq_true.1 muls_ok _ hx
  unfold mulOk at hok
  simp only at hok
  split at hok
  swap
  · cases hok
  rename_i kd a0 o1 y aT b0 ii ms sc en hln
  have hsh := List.all_eq_true.1 mma_shape _ hpm
  rw [Bool.and_eq_true] at hsh
  replace hsh := hsh.2
  rw [hln] at hsh
  split at hsh
  swap
  · cases hsh
  rename_i sa oa sb ob en' heq
  cases heq
  simp only [Bool.and_eq_true, decide_eq_true_eq, Nat.beq_eq, Option.isNone_iff_eq_none, List.isEmpty_iff] at hsh
  obtain ⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := hsh
  have hln' : line (W.st t i).pc = _ := hln
  simp only [Bool.and_eq_true] at hok
  obtain ⟨⟨⟨hy, hb⟩, hii⟩, hen⟩ := hok
  have vy := val hi hp rfl h24 _ _ hy (fun h => by simp only [h _ (List.mem_singleton.2 rfl)])
  have vb := val hi hp rfl h24 _ _ hb (fun h => by simp only [h _ (List.mem_singleton.2 rfl)])
  obtain ⟨ti, i1, i2⟩ := (Option.any_eq_true _ _).1 hii
  rw [Bool.and_eq_true] at i2
  have vi := rd_ok N.win N.lt32 N.on.2 i1
  have hids := List.all_eq_true.1 i2.2 (W.ρ t i 16708 - 1) (List.mem_range.2 (by omega))
  rw [show W.ρ t i 16708 - 1 + 1 = W.ρ t i 16708 by omega, ← only_eval i2.1] at hids
  obtain ⟨z, z1, z2⟩ := (Option.any_eq_true _ _).1 hids
  rw [Bool.and_eq_true, Nat.beq_eq, Nat.beq_eq] at z2
  obtain ⟨te, e1, e2⟩ := (Option.any_eq_true _ _).1 hen
  have ve := rd_ok N.win N.lt32 N.on.2 e1
  have hen0 : (te.eval (W.ρ t i) != 0) = decide (4 * (W.ρ t i 132001 + δ) + j ≠ 0) := by
    have hcase : ∀ x ∈ mulL, x.1 = 2177 ∧ x.2.1 = 0 ∧ x.2.2 = 0 ∨ x.1 ≠ 2177 ∧ (x.2.1 ≠ 0 ∨ x.2.2 ≠ 0) := by decide
    rcases hcase _ hx with ⟨p1, p2, p3⟩ | ⟨p1, p2⟩
    · simp only at p1 p2 p3
      rw [p1] at e2
      simp only [show Nat.beq 2177 2177 = true from rfl, Bool.cond_true] at e2
      rw [← strip_eval, sameT_eq e2, p2, p3, ← n6]
      simp only [Term.eval, op_ne, op_sel]
      have h9 : W.ρ t i 132002 % 2 ^ 32 = W.ρ t i 132002 := Nat.mod_eq_of_lt (by omega)
      rw [h9]
      by_cases h0 : W.ρ t i 132002 = 0
      · simp [h0]
      · simp [h0]
    · simp only at p1 p2
      rw [show Nat.beq (W.pc t i) 2177 = false from Bool.eq_false_iff.2 fun h => p1 (Nat.beq_eq.symm ▸ h), Bool.cond_false] at e2
      obtain ⟨_, h9, -⟩ := tried hi hp h24 e2
      have h9 : te.eval (W.ρ t i) ≠ 0 := by simpa [Nat.beq_eq, beq_dec] using h9
      rw [show (te.eval (W.ρ t i) != 0) = true by simpa using h9]
      symm; rw [decide_eq_true_eq]; omega
  -- the shape, from the table of units
  have hu := List.all_eq_true.1 units_ok _ (List.mem_range.2 N.lt)
  change unitOk (W.pc t i) = true at hu
  unfold unitOk at hu
  rw [hln] at hu
  simp only [Bool.and_eq_true, Option.any_eq_true] at hu
  obtain ⟨⟨⟨⟨-, ta, a1, a2⟩, -⟩, -⟩, ti', i1', i2'⟩ := hu.1
  obtain ⟨⟨-, ts, t1, t2⟩, tr, r1, r2⟩ := hu.2
  rw [i1] at i1'; cases i1'
  have hinst' : isInst (ti.eval (W.ρ t i)) = true := by
    have := List.all_eq_true.1 i2'.2 (W.ρ t i 16708 - 1) (List.mem_range.2 (by omega))
    rw [show W.ρ t i 16708 - 1 + 1 = W.ρ t i 16708 by omega] at this
    rw [only_eval i2.1]; exact this
  have hd := List.all_eq_true.1 prods_ok _ hx1
  simp only [hln] at hd
  obtain ⟨ta', a1', a3⟩ := (Option.any_eq_true _ _).1 hd
  rw [a1] at a1'; cases a1'
  have hva : ta.eval (W.ρ t i) = 240 * (n % 2) := by
    rw [← strip_eval, sameT_eq a3]
    simp only [Term.eval, op_mul, op_and, Nat.and_one_is_mod]
    rw [show W.ρ t i 131745 % 2 = n % 2 by omega]
    rcases Nat.mod_two_eq_zero_or_one n with e | e <;> simp [e]
  have lit : ∀ {q : Src Nat} {tm : Term} {m : Nat}, rd (bankAt (W.pc t i)) q = some tm → sameT (strip tm) (.lit m) = true → (W.st t i).val (env k d t) q = some m := fun h1 h2 => by
    rw [rd_ok N.win N.lt32 N.on.2 h1, ← strip_eval, sameT_eq h2]; rfl
  obtain ⟨X, ss, f, u, g1, g2, gf, go, gl, g3⟩ := N.rec_mul hln' hv
  obtain ⟨z', hz1, hz2⟩ := mma_n vi g1
  obtain ⟨p1, p2, hsc⟩ := mma_ids vi z1 g1
  have hacc := mma_acc ve g1
  have hok2 := List.all_eq_true.1 takes_ok _ hx1
  unfold takeOk at hok2
  simp only [hln, Bool.and_eq_true, Option.any_eq_true] at hok2
  obtain ⟨-, -, ti', i1', i3⟩ := hok2
  rw [i1] at i1'; cases i1'
  have hinst := List.all_eq_true.1 i3.2 (W.ρ t i 16708 - 1) (List.mem_range.2 (by omega))
  rw [show W.ρ t i 16708 - 1 + 1 = W.ρ t i 16708 by omega, ← only_eval i3.1, hz1, Option.any_some, Nat.beq_eq] at hinst
  have hn2 : n % 2 < 2 := Nat.mod_lt _ (by decide)
  obtain ⟨n1, ia, ib, acc, g4, rfl⟩ := mma_is W.set (rd_ok N.win N.lt32 N.on.2 a1) vy vb vi ve (lit t1 t2) (lit r1 r2) (by rw [hva]; omega) hinst' g1
  have hn1 : n1 = r16 (W.ρ t i 16708) := hz2.trans hinst
  obtain ⟨rfl, rfl⟩ : ia = j ∧ ib = j := by
    have := congrArg (Option.map fun s : Scales => (s.idA, s.idB)) hsc
    simp only [mmaX, Option.map_some, Option.some.injEq, Prod.mk.injEq] at this
    exact ⟨this.1.trans z2.1, this.2.trans z2.2⟩
  have hacc : acc = decide (4 * (W.ρ t i 132001 + δ) + ib ≠ 0) := by rw [← hen0]; exact hacc
  subst hacc
  obtain ⟨m, hm⟩ : ∃ m, r16 (W.ρ t i 16708) = 2 * m := ⟨(W.ρ t i 16708 + 15) / 16 * 8, by unfold r16; omega⟩
  have hm0 : 0 < m ∧ m ≤ 120 := by have : 16 ≤ r16 (W.ρ t i 16708) := by unfold r16; omega
                                   omega
  rw [hn1, hm] at g3 gf go
  rw [hn1, hm] at g1
  rw [show (16 * n + (W.ρ t i 132001 + δ)) % 5 = (W.ρ t i 132000 + δ) % 5 by omega, hm, show 2 * m / 2 = m by omega]
  obtain ⟨c, rfl, hc⟩ := sides_at W.set g2
  have go : rc.own = [rc.unit.map fun _ => .issue (.mma (ta.eval (W.ρ t i)) (256, 2 * m))] := go
  rw [hva] at go
  refine ⟨gl, go, fun h hh => ?_⟩
  obtain ⟨rs, ds, c', g, k1, k2, k3, k4⟩ := g3 h hh
  have e2 : [c 0, c 1].length = 2 := rfl
  rw [e2] at k3 k4
  have hci : [c 0, c 1][h]? = some (c h) := by rcases (show h = 0 ∨ h = 1 by omega) with rfl | rfl <;> rfl
  obtain rfl := Option.some.inj (hci.symm.trans k2)
  rw [hva] at k1 k3 k4 gf
  have hrd := mul_reads W.set hc (by omega) hm0.1 hm0.2 (Nat.mod_lt _ (by decide)) hj hh k1
  have hD : ∀ R < 128, ∀ M < 2 * m, ds[2 * m * R + M]? = some (.cell (ld t.1 + h) R (240 * (n % 2) + M)) := fun R hR M hM => by rw [sum_cells W.set (hc h hh).2 (by omega) (by omega) k3]; exact map_at (mul_cell hR hM) rfl
  have hne : ds.isEmpty = false := by
    cases ds with
    | nil => have := hD 0 (by decide) 0 (by omega); simp at this
    | cons => rfl
  rw [hne] at k4
  refine ⟨_, k4, rs, u h, ds, _, hrd, hD, fun l hl => by rw [sum_cells W.set (hc h hh).2 (by omega) (by omega) k3] at hl; obtain ⟨x, -, rfl⟩ := List.mem_map.1 hl; exact ⟨_, _, rfl⟩, rfl, fun {R M} hR hM {xs ys c0 wa wb r} q1 q2 q3 q4 q5 q6 q7 => ?_⟩
  have hlen : ∀ {j : Nat}, (∃ x, rs[j]? = some x) → ((List.range rs.length).map (u h))[j]? = some (u h j) := fun {j} ⟨x, hx⟩ => by
    rw [List.getElem?_map, List.getElem?_range (List.getElem?_eq_some_iff.1 hx).1]; rfl
  have hMm : M / m < 2 := Nat.div_lt_of_lt_mul (by omega)
  have ea : (env k d t).arch = Env.b300 := W.set.host.arch
  rw [ea] at gf
  refine part_packed rfl ((mul_out (h := h) hm0.1 hR hM (hlen (let ⟨A, h1, _⟩ := hrd.1; ⟨_, h1⟩)) (hlen (let ⟨A, h1, _⟩ := hrd.2.1 _ hMm; ⟨_, h1⟩)) q1 q2 ?_ (hlen (let ⟨A, h1, _⟩ := hrd.2.2.2.1; ⟨_, h1⟩)) (hlen (let ⟨A, h1, _⟩ := hrd.2.2.2.2; ⟨_, h1⟩)) q4 q5 gf).trans (congrArg some q7)) (dot_lt q6 q7)
  rw [← q3]
  split_ifs with hac
  · rw [hlen (let ⟨A, h1, _⟩ := hrd.2.2.1 hac; ⟨_, h1⟩), Option.bind_some]
  · rfl
end World
end Lachesis.MegaMoe
#print axioms Lachesis.MegaMoe.World.mul_at
