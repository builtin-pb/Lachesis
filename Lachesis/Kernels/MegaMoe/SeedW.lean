import Kernels.MegaMoe.SeedH
import Kernels.MegaMoe.RestA

/-! # The weights and the numbers of the pool's rows -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C} {t u : Thread k} {i j p x iu : Nat} {a : W.E}

theorem weight_num {B x : Nat} (hB : B + 371311872 ≤ 2 ^ 64) (hx : x < 17280) : ((B + x % 2 ^ 32 * (4 % 2 ^ 32)) % 2 ^ 64 + 192244992) % 2 ^ 64 = B + (192244992 + 4 * x) := by omega
/-- How a weight comes from line `L` over head `H` to a store at line `P` below `E`: its registers and numbers there, the row's number `v` and that number's head, and the branch that goes to `H` without one. -/
structure Weighs (P H E B L v vh g r r2 ao : Nat) (cb : Term) : Prop where
  read : rd (bankAt P) (.reg r) = some (.var g) ∧ rd (bankAt H) (.reg r) = some (.var g)
  load : line L = (none, .ld .weak (.sp .global) 4 [r] (.disp ao 64 192244992)) ∧ ((rd (bankAt L) (.disp ao 64 192244992)).any fun t => sameT (strip t) (.disp (.binary (.add 64) (.var 1036) (.binary (.mulWide 32 false) (.var v) (.lit 4))) 64 192244992)) = true
  way : domOk H [(H + 1, E)] = true ∧ predT H = [B, L] ∧ line B = (some (r2, true), .bra H) ∧ look (bankAt B) r2 = some cb ∧ (cutOf H).isSome
  own : ((List.range len).all fun p => !ownBy p v || Nat.beq p vh) = true ∧ ((List.range len).all fun p => !ownBy p g || Nat.beq p H) = true
  num : (B + 1 ≠ H ∧ 118 ≤ L ∧ L < H ∧ H < P ∧ P < E ∧ H < len) ∧ 100000 ≤ v ∧ 100000 ≤ g ∧ (vh < L ∨ E ≤ vh)
theorem weighs : Weighs 506 466 575 462 465 105127 395 106400 344 343 346 (.binary (.setp .ne 32 false) (.unary .mov (.var 2)) (.lit 0)) ∧ Weighs 773 736 847 732 735 110243 678 111264 551 550 553 (.binary (.setp .gt 32 false) (.unary .mov (.var 2)) (.lit 1)) := by
  constructor <;> constructor <;> decide +kernel
theorem weight_lines : line 506 = (none, .st .weak (.sp .global) 4 (.disp 385 64 246381312) [.reg 344]) ∧ line 773 = (none, .st .weak (.sp .global) 4 (.disp 589 64 246381312) [.reg 551]) ∧ headOf 510 ≤ 506 ∧ headOf 777 ≤ 773 := by decide +kernel

namespace World
/-- One place of the pool has one row. -/
theorem At.one {p x x' : Nat} (h : W.At p x) (h' : W.At p x') : x = x' := by
  obtain ⟨R, f, e, s, g1, g2, g3, g4, g5⟩ := h.listed
  obtain ⟨R', f', e', s', g1', g2', g3', g4', g5'⟩ := h'.listed
  have hs := (g1.exp (told_lanes W).each g1').1
  obtain ⟨rfl, rfl⟩ := cum_one (N := rowsOf C (rows k)) (by omega) (by omega) g4 g4' (g2.symm.trans (hs.trans g2'))
  exact listed_one g5 g5'
theorem At.low {p x : Nat} (h : W.At p x) : x < rows k ∧ x < 17280 ∧ p ≤ 21119 := by
  obtain ⟨R, f, e, s, g1, -, -, -, u, j, -, h1, rfl, -, -, h2, h3, -⟩ := h.listed
  have := (at335 h2 h3 h1).2.1
  exact ⟨this, Nat.lt_of_lt_of_le this (out_room W).2.2.2, g1.low (told_lanes W).each (sum_blk (told_lanes W).small)⟩
/-- The row of a lane's add, in the lane's numbers. -/
theorem AddOf.row (hd : W.AddOf p u iu a) (A : W.At p x) : W.ρ u iu (if W.pc u iu = 573 then 105127 else 110243) = x := by
  obtain ⟨d1, d2, y, d3⟩ := hd
  refine At.one (p := p) ⟨u, iu, ev_lt d3, past_of d3, ?_⟩ A
  rcases d1 with h | h
  · exact .inl ⟨h, by rw [← d2, place, ite_eq_left h], by rw [ite_eq_left h]⟩
  · exact .inr ⟨h, by rw [← d2, place, ite_eq_right (by omega)], by rw [ite_eq_right (by omega)]⟩

/-- **What a lane has as the weight to store** is what the host gave its row. -/
theorem weighed {P H E B L v vh g r r2 ao : Nat} {cb : Term} (O : Weighs P H E B L v vh g r r2 ao cb) (hi : i < (W.runs u).length) (hp : W.Past u i) (hpc : W.pc u i = P) (hcb : ∀ j ≤ (W.runs u).length, cb.eval (W.ρ u j) = 0) (hv : W.ρ u i v = x) (hx : x < 17280) :
    ∃ n < 2 ^ 32, (W.st u i).val (env k d u) (.reg r) = some n ∧ ∀ b < 4, bits n (8 * b) 8 = byte k d (inBuffer k (192244992 + 4 * x + b)) := by
  obtain ⟨⟨l2, l3⟩, ⟨l4, l5⟩, ⟨w1, w2, w3, w4, w5⟩, ⟨o1, o2⟩, ⟨n1, n2, n3, n4, n5, n6⟩, n7, n8, n9⟩ := O
  have T := W.way u
  obtain ⟨-, h64, h16⟩ := buf_room W
  have rg : ∀ {q}, within [(H + 1, E)] q = true ↔ H + 1 ≤ q ∧ q < E := fun {q} => by simp only [within, List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq]
  obtain ⟨j0, g1, g2, g3⟩ := T.since_dom w1 hi.le (rg.2 ⟨by change H + 1 ≤ W.pc u i; omega, by change W.pc u i < E; omega⟩) (T.pc_lt hi)
  have g2 : W.pc u j0 = H := g2
  obtain ⟨j1, rfl⟩ := has_pred g2 (by omega)
  have hj1 : j1 < (W.runs u).length := by omega
  have hpr := came_from W hj1 g2 n6 w5
  rw [w2] at hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr
  have hL : W.pc u j1 = L := hpr.resolve_left fun h => (took_br hj1 h w3 w4).1 (by rw [g2]; exact n1.symm) (hcb _ hj1.le)
  have hold : ∀ {v vh}, ((List.range len).all fun p => !ownBy p v || Nat.beq p vh) = true → 100000 ≤ v → ∀ {i j}, i ≤ j → j ≤ (W.runs u).length → (∀ q, i < q → q ≤ j → W.pc u q ≠ vh) → W.ρ u j v = W.ρ u i v := fun {v vh} h1 h2 {i j} h3 h4 h5 => T.hold (fun q hq ho => by
    have := List.all_eq_true.1 h1 q (List.mem_range.2 hq); rw [ho] at this; simpa using this) h2 h3 h4 h5
  have inside : ∀ q, j1 + 1 < q → q ≤ i → H < W.pc u q ∧ W.pc u q < E := fun q h1 h2 => rg.1 (g3 q h1 h2)
  -- the load
  have Nj := W.nx (List.getElem?_eq_getElem hj1)
  have hv1 : W.ρ u j1 v = x := by
    rw [← hv]; exact (hold o1 n7 (show j1 ≤ i by omega) hi.le fun q h1 h2 h3 => by
      rcases Nat.lt_or_eq_of_le (show j1 + 1 ≤ q from h1) with h | rfl
      · have := inside q h h2; omega
      · omega).symm
  have hadr : (W.st u j1).val (env k d u) (.disp ao 64 192244992) = some (bufA k + (192244992 + 4 * x)) := by
    obtain ⟨tm, h1, h2⟩ := (Option.any_eq_true _ _).1 l5
    rw [rd_ok Nj.win Nj.lt32 Nj.on.2 (by rw [show (W.st u j1).pc = L from hL]; exact h1), ← strip_eval, sameT_eq h2, show (192244992 : Int) = ((192244992 : Nat) : Int) from rfl, disp_eval]
    simp only [Term.eval, op_add, op_wide32, hv1, buf hj1.le (hp.mono (by omega)) (by omega) Nj.lt]
    exact congrArg some (weight_num h64 hx)
  obtain ⟨n, m1, m2, m3⟩ := host_word hj1 (hp.mono (by omega)) ((congrArg line hL).trans l4) hadr (by omega) (by omega) (by omega)
  refine ⟨n, m1, ?_, m3⟩
  have Nm := W.nx (List.getElem?_eq_getElem hi)
  rw [rd_ok Nm.win Nm.lt32 Nm.on.2 (a := .reg r) (by rw [show (W.st u i).pc = P from hpc]; exact l2), ← m2]
  have Nh := W.nx (List.getElem?_eq_getElem (show j1 + 1 < (W.runs u).length by omega))
  have h1 := rd_ok Nh.win Nh.lt32 Nh.on.2 (a := .reg r) (by rw [show (W.st u (j1 + 1)).pc = H from g2]; exact l3)
  refine Eq.trans ?_ h1.symm
  simp only [Term.eval]
  rw [hold o2 n8 (show j1 + 1 ≤ i by omega) hi.le fun q h1 h2 h3 => by have := inside q h1 h2; omega]

/-- **The store of the weight of the row that an add counts.** -/
theorem weight_put (hd : W.AddOf p u iu a) (A : W.At p x) : ∃ (w : W.E) (m n : Nat), n < 2 ^ 32 ∧ W.H.ev w = .own u (u, m) 0 (.acc ⟨gl k (bufA k + 246381312 + 4 * p) 4, .write .weak n⟩) ∧ ∀ b < 4, bits n (8 * b) 8 = byte k d (inBuffer k (192244992 + 4 * x + b)) := by
  have TN := told_all_right W
  obtain ⟨hB, h64, h16⟩ := buf_room W
  obtain ⟨-, hx, hlow⟩ := A.low
  have hrow := hd.row A
  obtain ⟨d1, d2, y0, d3⟩ := id hd
  have hiu := ev_lt d3
  have hpu := past_of d3
  have T := W.way u
  obtain ⟨_, _, AA⟩ := add_at TN.toLanes hiu hpu d1
  have hl1 := AA.l
  obtain ⟨m, m1, m2, m3, m4⟩ := origin_stored TN.toLanes hiu hpu d1
  have hml : m < (W.runs u).length := by omega
  obtain ⟨l1, l2, h1, h2⟩ := weight_lines
  -- four lines before the store of the row's number
  obtain ⟨m', hm', hpc, hsame⟩ : ∃ m' ≤ m, (W.pc u m' = 506 ∧ W.pc u iu = 573 ∨ W.pc u m' = 773 ∧ W.pc u iu = 845) ∧ ∀ v, 100000 ≤ v → W.ρ u m v = W.ρ u m' v := by
    rcases m2 with ⟨h, h'⟩ | ⟨h, h'⟩
    · obtain ⟨-, k2, -⟩ := T.at_ (q := 506) hml.le h (by decide) h1 (by decide)
      exact ⟨m - (510 - 506), Nat.sub_le .., .inl ⟨k2, h'⟩, fun v hv => T.still' (q := 506) hml.le h (by decide) h1 (by decide) (t := .var v) (by simp only [Term.avoids, Bool.or_eq_true, blt_dec, ble_dec, decide_eq_true_eq]; unfold ans; omega)⟩
    · obtain ⟨-, k2, -⟩ := T.at_ (q := 773) hml.le h (by decide) h2 (by decide)
      exact ⟨m - (777 - 773), Nat.sub_le .., .inr ⟨k2, h'⟩, fun v hv => T.still' (q := 773) hml.le h (by decide) h2 (by decide) (t := .var v) (by simp only [Term.avoids, Bool.or_eq_true, blt_dec, ble_dec, decide_eq_true_eq]; unfold ans; omega)⟩
  have hl' : m' < (W.runs u).length := by omega
  have hpm' : W.Past u m' := hpu.mono (by omega)
  have hln : ∀ j ≤ (W.runs u).length, W.ρ u j 2 = ln u := fun j h => ln_num h
  obtain ⟨r, aw, n, hline, hn, hval, hbits, hplc, hin⟩ : ∃ r aw n, line (W.pc u m') = (none, .st .weak (.sp .global) 4 (.disp aw 64 246381312) [.reg r]) ∧ n < 2 ^ 32 ∧ (W.st u m').val (env k d u) (.reg r) = some n ∧ (∀ b < 4, bits n (8 * b) 8 = byte k d (inBuffer k (192244992 + 4 * x + b))) ∧ plc W u m' = p ∧ W.pc u m' ∈ wtSt := by
    rcases hpc with ⟨h, h'⟩ | ⟨h, h'⟩
    · rw [ite_eq_left h'] at m4 hrow
      obtain ⟨n, e1, e2, e3⟩ := weighed weighs.1 hl' hpm' h (fun j hj => by simp only [Term.eval, op_ne, op_mov, hln j hj, AA.z h']; rfl) (by rw [← hsame _ (by decide), ← m4 105127 (by simp)]; exact hrow) hx
      exact ⟨_, _, n, (congrArg line h).trans l1, e1, e2, e3, by rw [← d2, plc, place, ite_eq_left (by omega), ite_eq_left h', m4 105125 (by simp), hsame _ (by decide)], by rw [h]; decide⟩
    · rw [ite_eq_right (by omega)] at m4 hrow
      obtain ⟨n, e1, e2, e3⟩ := weighed weighs.2 hl' hpm' h (fun j hj => by simp only [Term.eval, op_gt, op_mov, hln j hj]; exact ite_eq_right (by omega)) (by rw [← hsame _ (by decide), ← m4 110243 (by simp)]; exact hrow) hx
      exact ⟨_, _, n, (congrArg line h).trans l2, e1, e2, e3, by rw [← d2, plc, place, ite_eq_right (by omega), ite_eq_right (by omega), m4 110241 (by simp), hsame _ (by decide)], by rw [h]; decide⟩
  have hadr := ((plain_at hl' hpm' (.inl hin)).2.2.1 hin (.disp aw 64 246381312, 4) (by rw [hline]; exact .head _)).2
  rw [hplc] at hadr
  have hrec := (W.nx (List.getElem?_eq_getElem hl')).rec_st1 (show line (W.st u m').pc = _ from hline) hadr (W.set.glBytes u hB (by omega) (by omega) (by decide) (by omega)) hval
  obtain ⟨w, hw⟩ := hpu m' (by omega) ((own_of (List.getElem?_eq_getElem hl')).2 (by rw [hrec]; rfl) : ownAt W.runs u m' 0 0 = some _)
  rw [Nat.mod_eq_of_lt (show n < 2 ^ (8 * 4) by omega)] at hw
  exact ⟨w, m', n, hn, hw, hbits⟩
end World
end Lachesis.MegaMoe
