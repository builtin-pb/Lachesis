import Kernels.MegaMoeEightGpus.ProdB
import Kernels.MegaMoeEightGpus.ProdT
import Kernels.MegaMoeEightGpus.ProdU
import Kernels.MegaMoeEightGpus.LoadG2
import Kernels.MegaMoeEightGpus.CellsO

/-! # The record of a product, with its numbers -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World Numerics

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C} {t : Thread k} {i δ j : Nat} {rc : Rec}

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
def MulU (k : Job) (own : Bool) (c0 h s j n m : Nat) (acc : Bool) (U : List (Access Loc Nat .unit)) : Prop :=
  ∃ (rs : List (List Loc × AsyncOperand)) (u : Nat → Val) (D : List Loc) (V : Nat), Reads k own c0 (c0 + h) s j (192 * (n % 2)) m acc rs ∧ (∀ R < 128, ∀ M < 2 * m, D[2 * m * R + M]? = some (k.own (.cell (c0 + h) R (192 * (n % 2) + M)))) ∧ (∀ l ∈ D, ∃ x y, l = k.own (.cell (c0 + h) x y)) ∧
    U = rs.zipIdx.map (fun ((fp, op), j) => (⟨fp, .read .weak (.feed op) (u j)⟩ : Access Loc Nat .unit)) ++ [⟨D, .write .weak V⟩] ∧
    ∀ {R M : Nat}, R < 128 → M < 2 * m → ∀ {xs ys : Nat → Nat} {c wa wb r : Nat}, (∀ i < 32, (u 0).part (wideA own) (32 * R + i) = some (xs i)) → (∀ i < 32, (u (1 + M / m)).part 8 (32 * (M % m) + i) = some (ys i)) →
      (if acc then (u 3).part 32 (2 * m * R + M) else some 0) = some c → (u (3 + acc.toNat)).part 32 R = some wa → (u (4 + acc.toNat)).part 32 (R / 32 * (2 * m) + M) = some wb → c < 2 ^ 32 →
      dot (core (eltOf own)) blackwell [bits wa (8 * j) 8] [bits wb (8 * j) 8] ⟨(List.range 32).map xs, operand_length⟩ ⟨(List.range 32).map ys, operand_length⟩ c = some r → (Val.num V).part 32 (2 * m * R + M) = some r

namespace World
/-- **A product of the matrix unit**: its round `n` and step `q`, the task's rows `r` and whether it is the shared expert's, and its units; only a round's first product begins from zero. -/
theorem mul_at (TN : Sums W) (hr : (W.runs t)[i]? = some rc) (hp : W.Past t i) (hv : Valid (env k t) (W.st t i) rc (W.st t (i + 1))) (hx : (W.pc t i, δ, j) ∈ mulL) :
    wp t = 6 ∧ rk t = 0 ∧ ∃ (n q r kd : Nat) (own : Bool), rnd W t i = n + 1 ∧ stp W t i = begins W t.1 n + q + 1 ∧ q < lenAt W t.1 n ∧ W.Posted t.1 n 5 r ∧ 1 ≤ r ∧ r ≤ 192 ∧ W.Posted t.1 n 0 kd ∧ kd ≠ 0 ∧ own = decide (3 ≤ kd) ∧ rc.unit.length = 2 ∧ rc.own = [rc.unit.map fun _ => .issue (.mma (192 * (n % 2)) (256, r16 r))] ∧
      ∀ h < 2, ∃ U, rc.unit[h]? = some U ∧ MulU k own (ld t.1) h ((begins W t.1 n + q) % 6) j n (r16 r / 2) (decide (4 * q + j ≠ 0)) U := by
  have hi := (List.getElem?_eq_some_iff.1 hr).1
  have N := W.nx hr
  obtain ⟨hpm, hx1, hδ, hj⟩ := mul_lines.1 _ hx
  simp only at hpm hx1 hδ hj
  obtain ⟨hw, hrk, n, r, vx, vb, kd, acc, y, b, ii, en, sc, a, m1, m2, m3, m4, m5, m6, m7, hln, y1, b1, ⟨te, e1, e2⟩, gX⟩ := mma_set TN hr hp hv hx
  obtain ⟨n', x, w0, s1, s2, s3, s4, s5, s6, -⟩ := mat_step hi hp (List.mem_append_left _ hpm)
  obtain rfl : n' = n := by omega
  have hδ' : δ = if W.pc t i < 2281 then 0 else 1 := (by decide : ∀ x ∈ mulL, x.2.1 = if x.1 < 2281 then 0 else 1) _ hx
  obtain ⟨n2, g, t1, t2, -, t4⟩ := take_step hx1 hi hp hw hrk
  have hq : stp W t i = begins W t.1 n' + (x + δ) + 1 := by rw [s2, hδ']; split <;> omega
  obtain ⟨own, hown⟩ : ∃ own, own = decide (3 ≤ kd) := ⟨_, rfl⟩
  refine ⟨hw, hrk, n', x + δ, r, kd, own, m1, hq, by omega, m2, m3, m4, m6, m7, hown, ?_⟩
  have h24 : 24 ≤ W.pc t i ∧ W.pc t i < 6503 := (by decide : ∀ p ∈ mmaLs, 24 ≤ p ∧ p < 6503) _ hpm
  -- the operands
  have hok := List.all_eq_true.1 muls_ok _ hx
  unfold mulOk at hok
  simp only [hln, Bool.and_eq_true] at hok
  obtain ⟨⟨hy, hb⟩, hen⟩ := hok
  have look : ∀ {o : Src Nat} {v lo d : Nat}, (W.st t i).val (env k t) o = some v → ((rd (bankAt (W.pc t i)) o).any fun t' => onTurn (W.pc t i) t' && tryAt (W.pc t i) t' fun _ _ _ σ v => Nat.beq v (rowV (lo + d * ((σ 129442 + δ) % 6)) j)) = true → v = rowV (lo + d * ((begins W t.1 n' + (x + δ)) % 6)) j := fun {o v lo d} h1 h2 => by
    obtain ⟨tm, h3, h4⟩ := (Option.any_eq_true _ _).1 h2
    rw [Bool.and_eq_true] at h4
    obtain ⟨σ, h5, h6⟩ := tried hi hp h24 h4.2
    obtain ⟨u, h7, h8⟩ := List.any_eq_true.1 h4.1
    rw [Nat.beq_eq] at h8; subst h8
    rw [Nat.beq_eq, h6 _ h7 (by decide), t4, show g = begins W t.1 n' + (x + δ) by omega] at h5
    exact (Option.some.inj ((rd_ok N.win N.lt32 N.on.2 h3).symm.trans h1)).symm.trans h5
  obtain rfl := look y1 hy
  obtain rfl := look b1 hb
  have hacc : acc = decide (4 * (x + δ) + j ≠ 0) := by
    rw [e2]
    have hcase : ∀ x ∈ mulL, x.1 = 2223 ∧ x.2.1 = 0 ∧ x.2.2 = 0 ∨ x.1 ≠ 2223 ∧ (x.2.1 ≠ 0 ∨ x.2.2 ≠ 0) := by decide
    rcases hcase _ hx with ⟨p1, p2, p3⟩ | ⟨p1, p2⟩
    · simp only at p1 p2 p3
      have h11 := en2223
      rw [← p1, hln] at h11
      obtain ⟨te', e3, e4⟩ := (Option.any_eq_true _ _).1 h11
      rw [e1] at e3; cases e3
      rw [← strip_eval, sameT_eq e4, p2, p3]
      simp only [Term.eval, op_ne, op_sel, s6]
      have hx32 : x % 2 ^ 32 = x := Nat.mod_eq_of_lt (by have := len_two W t.1 n'; omega)
      rw [hx32]
      by_cases h0 : x = 0
      · simp [h0]
      · simp [h0]
    · simp only at p1 p2
      rw [Bool.or_eq_true] at hen
      obtain ⟨te', e3, e4⟩ := (Option.any_eq_true _ _).1 (hen.resolve_left fun h => p1 (Nat.beq_eq.symm ▸ h))
      rw [e1] at e3; cases e3
      obtain ⟨_, h9, -⟩ := tried hi hp h24 e4
      have h9 : te.eval (W.ρ t i) ≠ 0 := by simpa [Nat.beq_eq, beq_dec] using h9
      rw [show (te.eval (W.ρ t i) != 0) = true by simpa using h9]
      symm; rw [decide_eq_true_eq]; omega
  subst hacc
  have hcode : (if kd < 3 then 5 else 0 : Nat) = codeOf own := by
    rw [hown]; unfold codeOf
    by_cases h : kd < 3
    · rw [ite_eq_left h, decide_eq_false (by omega)]; rfl
    · rw [ite_eq_right h, decide_eq_true (by omega)]; rfl
  rw [hcode] at gX
  obtain ⟨X, ss, f, u, g1, g2, gf, go, gl, g3⟩ := N.rec_mul (show line (W.st t i).pc = _ from hln) hv
  obtain rfl := Option.some.inj (gX.symm.trans g1)
  have hn2 : n' % 2 < 2 := Nat.mod_lt _ (by decide)
  obtain ⟨m, hm⟩ : ∃ m, r16 r = 2 * m := ⟨(r + 15) / 16 * 8, by unfold r16; omega⟩
  have hm0 : 0 < m ∧ m ≤ 96 := by have : 16 ≤ r16 r := by unfold r16; omega
                                  have : r16 r ≤ 192 := by unfold r16; omega
                                  omega
  rw [hm] at g3 gf go gX g1
  rw [hm, show 2 * m / 2 = m by omega]
  have hs6 : (begins W t.1 n' + (x + δ)) % 6 < 6 := Nat.mod_lt _ (by decide)
  generalize (begins W t.1 n' + (x + δ)) % 6 = s at *
  obtain ⟨c, rfl, hc⟩ := sides_at W.set g2
  have go : rc.own = [rc.unit.map fun _ => .issue (.mma (192 * (n' % 2)) (256, 2 * m))] := go
  refine ⟨gl, go, fun h hh => ?_⟩
  obtain ⟨rs, ds, c', g, k1, k2, k3, k4⟩ := g3 h hh
  have e2 : [c 0, c 1].length = 2 := rfl
  rw [e2] at k3 k4
  have hci : [c 0, c 1][h]? = some (c h) := by rcases (show h = 0 ∨ h = 1 by omega) with rfl | rfl <;> rfl
  obtain rfl := Option.some.inj (hci.symm.trans k2)
  have hrd := mul_reads W.set hc (by omega) hm0.1 hm0.2 hs6 hj hh k1
  have hD : ∀ R < 128, ∀ M < 2 * m, ds[2 * m * R + M]? = some (k.own (.cell (ld t.1 + h) R (192 * (n' % 2) + M))) := fun R hR M hM => by rw [sum_cells W.set (hc h hh).2 (by omega) (by omega) k3]; exact map_at (mul_cell hR hM) rfl
  have hne : ds.isEmpty = false := by
    cases ds with
    | nil => have := hD 0 (by decide) 0 (by omega); simp at this
    | cons => rfl
  rw [hne] at k4
  refine ⟨_, k4, rs, u h, ds, _, hrd, hD, fun l hl => by rw [sum_cells W.set (hc h hh).2 (by omega) (by omega) k3] at hl; obtain ⟨x, -, rfl⟩ := List.mem_map.1 hl; exact ⟨_, _, rfl⟩, rfl, fun {R M} hR hM {xs ys c0 wa wb r} q1 q2 q3 q4 q5 q6 q7 => ?_⟩
  have hlen : ∀ {j : Nat}, (∃ x, rs[j]? = some x) → ((List.range rs.length).map (u h))[j]? = some (u h j) := fun {j} ⟨x, hx⟩ => by
    rw [List.getElem?_map, List.getElem?_range (List.getElem?_eq_some_iff.1 hx).1]; rfl
  have hMm : M / m < 2 := Nat.div_lt_of_lt_mul (by omega)
  have ea : (env k t).arch = Env.b300 := (env_arch t).trans W.set.host.arch
  rw [ea] at gf
  refine part_packed rfl ((mul_out (h := h) hm0.1 hR hM (hlen (let ⟨A, h1, _⟩ := hrd.1; ⟨_, h1⟩)) (hlen (let ⟨A, h1, _⟩ := hrd.2.1 _ hMm; ⟨_, h1⟩)) q1 q2 ?_ (hlen (let ⟨A, h1, _⟩ := hrd.2.2.2.1; ⟨_, h1⟩)) (hlen (let ⟨A, h1, _⟩ := hrd.2.2.2.2; ⟨_, h1⟩)) q4 q5 gf).trans (congrArg some q7)) (dot_lt q6 q7)
  rw [← q3]
  split_ifs with hac
  · rw [hlen (let ⟨A, h1, _⟩ := hrd.2.2.1 hac; ⟨_, h1⟩), Option.bind_some]
  · rfl
end World
end Lachesis.MegaMoeEightGpus
