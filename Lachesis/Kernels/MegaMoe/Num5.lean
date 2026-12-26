import Kernels.MegaMoe.Num3
import Kernels.MegaMoe.MidI

/-! # In a run that ends every row of results is stored -/

namespace Lachesis.MegaMoe.Num
open Lachesis.MegaMoe Front Flow Warp Exec World Epi

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C} {N : Nat → Nat} {t u v : Thread k} {i j : Nat}

/-- The test by which a lane without a row leaves a round. -/
theorem geT_is {ρ : Valuation} {w l c : Nat} (q1 : ρ 284 = w) (q2 : ρ 2 = l) (hw : 8 ≤ w ∧ w < 16) (hl32 : l < 32) (hc : c ≤ 112) : (geT c).eval ρ = 0 ↔ 2 * (w % 4) + l / 16 + 120 * ((w - 8) / 4) + c < ρ 23676 % 2 ^ 32 := by
  have plv : (plT c).eval ρ = 2 * (w % 4) + l / 16 + 120 * ((w - 8) / 4) + c := by
    have e1 : AluOp.apply (.shl 32) [AluOp.apply (.and 32) [w, 3], 1] = 2 * (w % 4) := by rw [op_shl _ _ _ (by decide) (by decide), op_and]; exact and_3 _ hw.2
    have e2 : AluOp.apply (.shr 32 false) [l, 4] = l / 16 := by rw [op_shr _ _ _ (by decide) (by decide)]; omega
    unfold plT
    cases h0 : Nat.beq c 0 with
    | true => rw [Nat.beq_eq] at h0; simp only [Bool.cond_true, Flow.Term.eval, hfT_eval q1 hw, q1, q2, e1, e2, op_add]; omega
    | false => simp only [Bool.cond_false, Flow.Term.eval, hfT_eval q1 hw, q1, q2, e1, e2, op_add]; omega
  simp only [geT, Flow.Term.eval, plv, op_ge]
  split
  · constructor
    · intro h; cases h
    · intro h; omega
  · constructor
    · intro _; omega
    · intro _; rfl

/-- A round's branches out, as far as piece `K`'s. -/
def exits (K : Nat) : List (Nat × Nat) := outG.filterMap fun x => if 40 * (K / 5) ≤ x.2.2.2.2 ∧ x.2.2.2.2 ≤ 8 * K then (match line x.2.1 with | (some (_, true), .bra q) => some (x.2.1, q) | _ => none) else none
def entry2 (rr : Nat) : Nat := [4952, 5097, 5243].getD rr 0
theorem exits_ok : (outG.all fun x => match line x.2.1 with | (some (g, true), .bra q) => !Nat.beq q (x.2.1 + 1) && Nat.ble 4952 x.2.1 && Nat.blt x.2.1 5391 && (match look (bankAt x.2.1) g with | some t => sameT (strip t) (geT x.2.2.2.2) | none => false) | _ => false) = true := by decide +kernel
theorem walks2_ok : (tails.all fun g => ontoOk (entry2 (g.K / 5)) g.st 2918 [(entry2 (g.K / 5), g.st)] (exits g.K)) = true ∧ ontoOk 2919 2959 2918 [(2919, 2959), (5395, 5924)] [] = true ∧ Warp.succs 2918 (line 2918).1 (line 2918).2 = [2919] ∧ ontoOk 4924 4946 2918 [(4924, 4946)] [] = true ∧
    ontoOk 4952 5096 2918 [(4952, 5096)] [] = true ∧ ontoOk 5097 5242 2918 [(5097, 5242)] [] = true := by decide +kernel

/-- **In a run that ends a lane stores its row of results**, in each piece where the task's block has it. -/
theorem storer (TN : Totals W (rowsOf C (rows k))) (hx : (k.prog d).Executes W.runs W.H) (hc : (k.prog d).Complete W.runs) {c n b s r : Nat} (hj : Job W c n 2 b s) (hw : 8 ≤ wp v) (hv : ld v.1 = ld c) (h5 : Posted W c n 5 r) {g : Tail} (hg : g ∈ tails) (hr : 120 * ((wp v - 8) / 4) + 8 * g.K + (2 * (wp v % 4) + ln v / 16) < r) :
    ∃ i, i < (W.runs v).length ∧ W.Past v (i + 1) ∧ W.pc v i = g.st ∧ World.rnd W v i = n + 1 := by
  have T := W.way v
  obtain ⟨r1, r2, a1, a2, a3, -, a5, -, a7, -, a9⟩ := gone_through hx hc hj (by decide) (v := v) ⟨by omega, by omega⟩ hv
  rw [epi_lp hw] at a5 a7
  have a5 : W.pc v r1 = 2918 := a5
  have a7 : W.pc v r2 = 2918 := a7
  obtain ⟨o0, o1, o2, o3, o4, o5⟩ := walks2_ok
  have ne : ∀ {x}, x ≤ r2 → W.pc v x ≠ 2918 → x + 1 ≤ r2 := fun {x} h1 h2 => by
    rcases Nat.lt_or_eq_of_le h1 with h | rfl
    · exact h
    · exact absurd a7 h2
  have b0 : W.pc v (r1 + 1) = 2919 := by
    rcases T.goes (i := r1) (by omega) with h | ⟨h, -⟩
    · exact absurd h (by have := T.pc_lt (i := r1 + 1) (by omega); omega)
    · rw [show (W.st v r1).pc = 2918 from a5, o2, List.mem_singleton] at h; exact h
  obtain ⟨m, b1, b2, b3, -⟩ := onto o1 b0 a2 a7 (by omega) (fun _ _ _ _ h => by cases h)
  -- the task is of the second matrix
  have b4 : W.pc v (m + 1) = 4924 := by
    by_contra hne
    have h9 := (took_br (by omega) b3 kind_split.1 kind_split.2).2 hne
    obtain ⟨n0, u, iu, e1, e2, -⟩ := epi_task (by omega) (a3.mono b2) (.inl (by omega)) (t := v) (i := m)
    rw [a9 m (by omega) b2] at e1
    obtain rfl : n0 = n := by omega
    have hk := post_pair ⟨u, iu, e2⟩ hj.1 hv
    simp only [Flow.Term.eval, hk] at h9
    exact absurd h9 (by decide)
  have tells : ∀ {p c a H E : Nat} {bb : Bool}, (p, c, a, bb, H, E) ∈ testL → ∀ {x}, r1 < x → x < r2 → W.pc v x = p → 120 * ((wp v - 8) / 4) + c < r → W.pc v (x + 1) = H := fun {p c a H E bb} h1 {x} x1 x2 h2 h3 => by
    obtain ⟨n', r', d1, d2, d3⟩ := test_says TN h1 (show x < (W.runs v).length by omega) (a3.mono x2.le) hw h2
    rw [a9 x x1 x2.le] at d1
    obtain rfl : n' = n := by omega
    obtain rfl := post_pair d2 h5 hv
    exact d3.2 h3
  have hK : g.K < 15 := (Tail.all hg).ord.2.2.2.2.2.2.2.2
  have hrr : g.K / 5 = 0 ∨ g.K / 5 = 1 ∨ g.K / 5 = 2 := by omega
  obtain ⟨m0, c1, c2, c3⟩ : ∃ m0, r1 < m0 ∧ m0 ≤ r2 ∧ W.pc v m0 = entry2 (g.K / 5) := by
    have f0 := ne b2 (by rw [b3]; decide)
    obtain ⟨x0, d1, d2, d3, -⟩ := onto o3 b4 a2 a7 f0 (fun _ _ _ _ h => by cases h)
    have f1 := ne d2 (by rw [d3]; decide)
    have e0 := tells (show (4946, 0, 0, true, 4952, 5391) ∈ testL by decide) (by omega) f1 d3 (by omega)
    rcases hrr with h | h | h
    · exact ⟨x0 + 1, by omega, f1, by rw [h]; exact e0⟩
    all_goals
      obtain ⟨x1, d4, d5, d6, -⟩ := onto o4 e0 a2 a7 f1 (fun _ _ _ _ h => by cases h)
      have f2 := ne d5 (by rw [d6]; decide)
      have e1 := tells (show (5096, 40, 1, false, 5097, 5391) ∈ testL by decide) (by omega) f2 d6 (by omega)
    · exact ⟨x1 + 1, by omega, f2, by rw [h]; exact e1⟩
    · obtain ⟨x2, d7, d8, d9, -⟩ := onto o5 e1 a2 a7 f2 (fun _ _ _ _ h => by cases h)
      have f3 := ne d8 (by rw [d9]; decide)
      have e2 := tells (show (5242, 80, 3, false, 5243, 5391) ∈ testL by decide) (by omega) f3 d9 (by omega)
      exact ⟨x2 + 1, by omega, f3, by rw [h]; exact e2⟩
  -- the branches out are not taken
  obtain ⟨i, e1, e2, e3, -⟩ := onto (List.all_eq_true.1 o0 g hg) c3 a2 a7 c2 fun x x1 x2 e he hpe hq => by
    unfold exits at he
    obtain ⟨⟨p, br, H, vr, c'⟩, hm, he⟩ := List.mem_filterMap.1 he
    split at he
    swap; · cases he
    rename_i hcc
    dsimp only at hcc he
    have ok := List.all_eq_true.1 exits_ok _ hm
    dsimp only at ok
    split at he
    swap; · cases he
    rename_i gd q hln
    cases Option.some.inj he
    dsimp only at hpe hq
    rw [hln] at ok
    simp only [Bool.and_eq_true, Bool.not_eq_true', ble_dec, blt_dec, decide_eq_true_eq] at ok
    obtain ⟨⟨⟨k1, k2⟩, k3⟩, k4⟩ := ok
    have k1 : q ≠ br + 1 := fun h => by rw [h, Nat.beq_refl] at k1; cases k1
    split at k4
    swap; · cases k4
    rename_i cond hcond
    have hxl : x < (W.runs v).length := by omega
    have hpx : W.Past v x := a3.mono x2.le
    have h9 := (took_br hxl hpe hln hcond).1 (by rw [hq]; exact k1)
    rw [← strip_eval, sameT_eq k4] at h9
    obtain ⟨n', l1, l2, l3, l4, -⟩ := load_rows TN hxl hpx (by omega) hw
    rw [a9 x (by omega) x2.le] at l1
    obtain rfl : n' = n := by omega
    have h10 := post_pair l2 h5 hv
    refine h9 ((geT_is (w := wp v) ((fit hxl.le hpx (by omega)).1.base 284 rfl) (ln_num hxl.le) ⟨hw, W.wp_lt v⟩ (ln_lt v) (by omega)).2 ?_)
    rw [Nat.mod_eq_of_lt (show W.ρ v x 23676 < 2 ^ 32 by omega), h10]; omega
  have hlt : i < r2 := lt_of_le_of_ne e2 fun h => by
    rw [h, a7] at e3
    have := (Tail.all hg).ord; omega
  exact ⟨i, by omega, a3.mono hlt, e3, a9 i (by omega) e2⟩
end Lachesis.MegaMoe.Num
#print axioms Lachesis.MegaMoe.Num.storer
