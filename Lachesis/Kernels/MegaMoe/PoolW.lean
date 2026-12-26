import Kernels.MegaMoe.PoolP

/-! # Where a turn's plain stores put a row's scales, weight and origin -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World Iv

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C} {N : Nat → Nat}

/-- The word among 256 in which row `r` of a block keeps a scale. -/
def scr (r : Nat) : Nat := (r / 128) * 128 + (r % 32) * 4 + r / 32 % 4
theorem scr_back : ∀ r < 240, scr r / 128 * 128 + scr r / 4 % 32 + scr r % 4 * 32 = r := by decide +kernel
theorem scr_inj {r r' : Nat} (h : r < 240) (h' : r' < 240) (e : scr r = scr r') : r = r' := by rw [← scr_back r h, ← scr_back r' h', e]
theorem scr_lt {r : Nat} (h : r < 240) : scr r < 256 := by unfold scr; omega

def blkQ (v : Nat) : Term := .binary (.sub 32) (quoP v) (.binary (.mulLo 32) (.binary (.mulHi 32 false) (quoP v) (.lit 48806447)) (.lit 88))
def rowQ (v : Nat) : Term := .binary (.sub 32) (.var v) (.binary (.mulLo 32) (quoP v) (.lit 240))
def scaleQ (g v : Nat) : Term := .disp (.binary (.add 64) (.var 1036) (.binary (.mulWide 32 false) (.binary (.add 32) (.var g) (.binary (.shl 32) (blkQ v) (.lit 8))) (.lit 4))) 64 235567872
def wordQ (o : AluOp) (L : Term) (v : Nat) : Term := .binary o (.binary o (.binary o (.binary (.and 32) (rowQ v) (.lit 128)) (.binary (.mulLo 32) L (.lit 168960))) (.binary (.and 32) (.binary (.shl 32) (rowQ v) (.lit 2)) (.lit 124))) (.binary (.and 32) (.binary (.shr 32 false) (rowQ v) (.lit 5)) (.lit 3))
theorem lines_scale : (gtaps (line 496).2).all (fun x => Nat.beq x.2 4 && (rd (bankAt 496) x.1).any fun t => sameT (strip t) (scaleQ 4036 3852)) = true ∧ (gtaps (line 763).2).all (fun x => Nat.beq x.2 4 && (rd (bankAt 763) x.1).any fun t => sameT (strip t) (scaleQ 6172 6012)) = true ∧
    ((raw 492).any fun t => sameT (strip t) (wordQ (.or 32) (.var 2) 3852)) = true ∧ ((raw 759).any fun t => sameT (strip t) (wordQ (.add 32) (.binary (.and 32) (.var 2) (.lit 15)) 6012)) = true := by decide +kernel
theorem lines_shfl : line 469 = (none, .shfl .idx 352 353 (.reg 284) (.reg 272) (.imm 31) (.imm 4294967295)) ∧ line 739 = (none, .shfl .idx 559 560 (.reg 284) (.reg 272) (.imm 31) (.imm 4294967295)) ∧ rd (bankAt 469) (.reg 284) = some (.var 105125) ∧ rd (bankAt 739) (.reg 284) = some (.var 110241) ∧
    rd (bankAt 469) (.reg 272) = some (.binary (.shr 32 false) (.unary .mov (.var 2)) (.lit 4)) ∧ rd (bankAt 739) (.reg 272) = some (.binary (.shr 32 false) (.unary .mov (.var 2)) (.lit 4)) ∧ headOf 496 = 466 ∧ headOf 763 = 736 ∧
    line 470 = (some (347, true), .bra 497) ∧ look (bankAt 470) 347 = some (.binary (.setp .gt 32 false) (.unary .mov (.var 2)) (.lit 15)) := by decide +kernel
/-- The pieces of a word's number do not overlap. -/
theorem bits_or : ∀ l < 16, ∀ r < 240, ((((((r &&& 128) % 2 ^ 32) ||| ((l * 168960) % 2 ^ 32)) % 2 ^ 32) ||| (((r * 2 ^ 2) % 2 ^ 32 &&& 124) % 2 ^ 32)) % 2 ^ 32 ||| ((r % 2 ^ 32 / 2 ^ 5 &&& 3) % 2 ^ 32)) % 2 ^ 32 = 168960 * l + scr r := by decide +kernel
theorem bits_add : ∀ l < 32, ∀ r < 240, ((((((r &&& 128) % 2 ^ 32) + (((l &&& 15) % 2 ^ 32 * 168960) % 2 ^ 32)) % 2 ^ 32) + (((r * 2 ^ 2) % 2 ^ 32 &&& 124) % 2 ^ 32)) % 2 ^ 32 + ((r % 2 ^ 32 / 2 ^ 5 &&& 3) % 2 ^ 32)) % 2 ^ 32 = 168960 * (l % 16) + scr r := by decide +kernel

theorem rowQ_eval {ρ : Valuation} {v p : Nat} (hv : ρ v = p) (h : p ≤ 21119) : (rowQ v).eval ρ = p % 240 := by
  simp only [rowQ, Term.eval, quoP_eval hv h, hv, op_mul]
  rw [op_sub _ _ _ (by omega)]; omega
theorem blkQ_eval {ρ : Valuation} {v p : Nat} (hv : ρ v = p) (h : p ≤ 21119) : (blkQ v).eval ρ = p / 240 := by
  simp only [blkQ, Term.eval, quoP_eval hv h]
  have hq : p / 240 ≤ 87 := by omega
  generalize p / 240 = q at hq
  have e1 : AluOp.apply (.mulHi 32 false) [q, 48806447] = 0 := by rw [op_hi]; exact Nat.div_eq_of_lt (by omega)
  rw [e1, op_mul, op_sub _ _ _ (by omega)]; omega
theorem scale_num {B x b : Nat} (hB : B + 371311872 ≤ 2 ^ 64) (hx : x < 2534656) (hb : b ≤ 87) : ((B + ((x + b * 2 ^ 8 % 2 ^ 32) % 2 ^ 32) % 2 ^ 32 * (4 % 2 ^ 32)) % 2 ^ 64 + 235567872) % 2 ^ 64 = B + 235567872 + 4 * (x + 256 * b) := by omega
theorem scaleQ_eval {ρ : Valuation} {g v p B x : Nat} (hv : ρ v = p) (h : p ≤ 21119) (hg : ρ g = x) (hx : x < 2534656) (hb : ρ 1036 = B) (hB : B + 371311872 ≤ 2 ^ 64) : (scaleQ g v).eval ρ = B + 235567872 + 4 * (x + 256 * (p / 240)) := by
  rw [scaleQ, show (235567872 : Int) = ((235567872 : Nat) : Int) from rfl, disp_eval]
  simp only [Term.eval, blkQ_eval hv h, hg, hb, op_add, op_wide32, op_shl _ _ _ (show 8 ≤ 32 by decide) (show 8 < 2 ^ 32 by decide)]
  exact scale_num hB hx (by omega)

namespace World
/-- **The place that a store of a scale is made for**, told by lane 0 or 1 of the warp in the same turn. -/
theorem told_place {t : Thread k} {i p s v x : Nat} (hs : (p, s, v, x) ∈ [(496, 469, 105125, 353), (763, 739, 110241, 560)]) (hi : i < (W.runs t).length) (hp : W.Past t i) (hpc : W.pc t i = p) :
    ∃ (u : Thread k) (j : Nat), Mate u t ∧ ln u = ln t / 16 ∧ j < (W.runs u).length ∧ W.Past u j ∧ W.pc u j = s ∧ trn W u j = trn W t i ∧ W.ρ t i (ans s 0) = W.ρ u j v := by
  have T := W.way t
  obtain ⟨l1, l2, r1, r2, q1, q2, h1, h2, -⟩ := lines_shfl
  have key : ∀ {x0 : Nat}, line s = (none, .shfl .idx x0 x (.reg 284) (.reg 272) (.imm 31) (.imm 4294967295)) → x0 ≠ x → rd (bankAt s) (.reg 284) = some (.var v) → rd (bankAt s) (.reg 272) = some (.binary (.shr 32 false) (.unary .mov (.var 2)) (.lit 4)) → headOf p ≤ s → s < p → p < len → ¬(s ≤ 846 ∧ 846 < p) → v < 2 ^ 32 → (∀ (u : Thread k) (j : Nat), j ≤ (W.runs u).length → W.ρ u j v ≤ 21119) → ∃ (u : Thread k) (j : Nat), Mate u t ∧ ln u = ln t / 16 ∧ j < (W.runs u).length ∧ W.Past u j ∧ W.pc u j = s ∧ trn W u j = trn W t i ∧ W.ρ t i (ans s 0) = W.ρ u j v := fun {x0} hl hx hr hq hh hsp hpl h8 _ hlow => by
    obtain ⟨m1, m2, m3, m4⟩ := ans_seen W hi hpc hh hsp
    have m0 := (T.at_ (q := s) hi.le hpc hpl hh hsp).1
    have hln : W.ρ t (i - (p - s)) 2 = ln t := ln_num m1.le
    have h32 := ln_lt t
    have hq' : (Term.binary (.shr 32 false) (.unary .mov (.var 2)) (.lit 4)).eval (W.ρ t (i - (p - s))) = ln t / 16 := by
      simp only [Term.eval, op_mov, hln, op_shr _ _ _ (show 4 ≤ 32 by decide) (show 4 < 2 ^ 32 by decide)]; omega
    obtain ⟨n, ⟨u, j, c1, c2, c3, c4, c5, c6, c7, c8⟩, g5⟩ := shfl_idx m1 (hp.mono m2.le) (hp _ m2) (by rw [m3]; exact hl) hx (by rw [m3]; exact hr) (by rw [m3]; exact hq) (by rw [hq']; omega)
    have hm : Mate u t := ⟨c1, c2⟩
    have ms : (line s).2.mask.isSome := by rw [hl]; rfl
    have hT := (at_meet hm c4 m1 c5 (hp.mono m2.le) (by rw [c7, m3]; exact ms) (by rw [m3]; exact ms) c6).2
    have e2 : trn W t (i - (p - s)) = trn W t i := T.cnt_same (Nat.sub_le ..) fun m g1 g2 hq => by
      obtain ⟨-, g3, -⟩ := T.at_ (q := s + (m - (i - (p - s)))) hi.le hpc hpl (by omega) (by omega)
      rw [show i - (p - (s + (m - (i - (p - s))))) = m by omega, hq] at g3
      exact h8 ⟨by omega, by omega⟩
    refine ⟨u, j, hm, c3.trans hq', c4, c5, c7.trans m3, (hT.cnt 846 (by decide +kernel)).trans e2, ?_⟩
    rw [m4 0 (by decide), hl]
    change ((W.st t (i - (p - s) + 1)).regs x0).getD 0 = _
    have := hlow u j c4.le
    rw [g5, Option.getD_some, c8, Term.eval, Nat.mod_eq_of_lt (by omega)]
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hs
  rcases hs with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
  · exact key l1 (by decide) r1 q1 (by rw [h1]; decide) (by decide) (by decide) (by decide) (by decide) fun u j h => (pool_low j h).1
  · exact key l2 (by decide) r2 q2 (by rw [h2]; decide) (by decide) (by decide) (by decide) (by decide) fun u j h => (pool_low j h).2

/-- **Where a store of a scale goes**: column `ln t % 16` of the scales, the block's 256 words, the row's among them. -/
theorem scale_put {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hpc : W.pc t i = 496 ∨ W.pc t i = 763) :
    ∃ (u : Thread k) (j : Nat), Mate u t ∧ ln u = ln t / 16 ∧ j < (W.runs u).length ∧ W.Past u j ∧ W.TellsAt u j ∧ trn W u j = trn W t i ∧ plc W u j ≤ 21119 ∧ (W.pc t i = 496 ↔ W.pc u j < 575) ∧
      ∀ y ∈ gtaps (line (W.pc t i)).2, y.2 = 4 ∧ (W.st t i).val (env k d t) y.1 = some (bufA k + 235567872 + 4 * (168960 * (ln t % 16) + 256 * (plc W u j / 240) + scr (plc W u j % 240))) := by
  have T := W.way t
  have Nx := W.nx (List.getElem?_eq_getElem hi)
  have h32 := ln_lt t
  have hln : ∀ m ≤ (W.runs t).length, W.ρ t m 2 = ln t := fun m h => ln_num h
  obtain ⟨-, h64, h16⟩ := buf_room W
  have hbf := buf hi.le hp (by omega) Nx.lt
  obtain ⟨s1, s2, s3, s4⟩ := lines_scale
  obtain ⟨-, -, -, -, -, -, h1, h2, h3, h4⟩ := lines_shfl
  have key : ∀ {p s s' v x g : Nat} {tw : Term}, (p, s, v, x) ∈ [(496, 469, 105125, 353), (763, 739, 110241, 560)] → W.pc t i = p → ans s' 0 = g → (raw s').any (fun t => sameT (strip t) tw) = true → headOf p ≤ s → s < s' → s' < p → p < len → (∀ (u : Thread k) (j : Nat), W.pc u j = s → plc W u j = W.ρ u j v) →
      (∀ (u : Thread k) (j : Nat), j ≤ (W.runs u).length → W.ρ u j v ≤ 21119) → (∀ m ≤ (W.runs t).length, ∀ q ≤ 21119, W.ρ t m (ans s 0) = q → tw.eval (W.ρ t m) = 168960 * (ln t % 16) + scr (q % 240)) →
      (gtaps (line p).2).all (fun x => Nat.beq x.2 4 && (rd (bankAt p) x.1).any fun t => sameT (strip t) (scaleQ g (ans s 0))) = true →
      ∃ (u : Thread k) (j : Nat), Mate u t ∧ ln u = ln t / 16 ∧ j < (W.runs u).length ∧ W.Past u j ∧ W.pc u j = s ∧ trn W u j = trn W t i ∧ plc W u j ≤ 21119 ∧ ∀ y ∈ gtaps (line (W.pc t i)).2, y.2 = 4 ∧ (W.st t i).val (env k d t) y.1 = some (bufA k + 235567872 + 4 * (168960 * (ln t % 16) + 256 * (plc W u j / 240) + scr (plc W u j % 240))) := fun {p s s' v x g tw} hs hpc hg hraw hh h5 h6 h7 hplc hlow htw htap => by
    obtain ⟨u, j, a1, a2, a3, a4, a5, a6, a7⟩ := told_place hs hi hp hpc
    have hl := hlow u j a3.le
    obtain ⟨m1, m2, m3, m4⟩ := ans_seen W hi hpc (q := s') (hh.trans h5.le) h6
    have Nm := W.nx (List.getElem?_eq_getElem m1)
    obtain ⟨tr, k1, k2⟩ := (Option.any_eq_true _ _).1 hraw
    have k3 := raw_ok Nm (show raw (W.st t _).pc = some tr by rw [show (W.st t _).pc = s' from m3]; exact k1)
    have k4 : W.ρ t (i - (p - s')) (ans s 0) = W.ρ u j v := by
      rw [← a7]
      exact (T.still' (q := s') hi.le hpc h7 (hh.trans h5.le) h6.le (t := .var (ans s 0)) (by simp only [Term.avoids, Bool.or_eq_true, blt_dec, ble_dec, decide_eq_true_eq]; unfold ans; omega)).symm
    have k5 : W.ρ t i g = 168960 * (ln t % 16) + scr (plc W u j % 240) := by
      rw [← hg, m4 0 (by decide), hplc u j a5, ← htw _ m1.le _ hl k4, ← sameT_eq k2, strip_eval]
      rw [show (W.st t (i - (p - s'))).pc = s' from m3] at k3; exact k3
    refine ⟨u, j, a1, a2, a3, a4, a5, a6, by rw [hplc u j a5]; exact hl, fun y hy => ?_⟩
    have k6 := List.all_eq_true.1 htap y (hpc ▸ hy)
    rw [Bool.and_eq_true, Nat.beq_eq] at k6
    obtain ⟨ty, k7, k8⟩ := (Option.any_eq_true _ _).1 k6.2
    refine ⟨k6.1, ?_⟩
    have k9 := scr_lt (show plc W u j % 240 < 240 from Nat.mod_lt _ (by decide))
    rw [rd_ok Nx.win Nx.lt32 Nx.on.2 (show rd (bankAt (W.st t i).pc) y.1 = some ty by rw [show (W.st t i).pc = p from hpc]; exact k7), ← strip_eval, sameT_eq k8, scaleQ_eval (a7.trans (hplc u j a5).symm) (by rw [hplc u j a5]; exact hl) k5 (by omega) hbf h64]
    congr 1; omega
  rcases hpc with h | h
  · have hb := T.passed1 (i := i) (p := 496) (q := 470) (r := 347) (u := 497) hi.le h (by decide) (by rw [h1]; decide) (by decide) h3 h4 (by decide)
    simp only [Term.eval, op_gt, op_mov, hln i hi.le] at hb
    have h15 : ln t < 16 := by by_contra hc; rw [ite_eq_left (by omega)] at hb; cases hb
    obtain ⟨u, j, a1, a2, a3, a4, a5, a6, a7, a8⟩ := key (p := 496) (s := 469) (s' := 492) (.head _) h rfl s3 (by rw [h1]; decide) (by decide) (by decide) (by decide) (fun u j h => by unfold plc; rw [h]; rfl) (fun u j h => (pool_low j h).1) (fun m hm q hq e => by
      simp only [wordQ, Term.eval, rowQ_eval (v := 3852) e hq, hln m hm, op_and, op_or, op_mul, op_shl _ _ _ (show 2 ≤ 32 by decide) (show 2 < 2 ^ 32 by decide), op_shr _ _ _ (show 5 ≤ 32 by decide) (show 5 < 2 ^ 32 by decide)]
      rw [bits_or _ h15 _ (Nat.mod_lt _ (by decide)), Nat.mod_eq_of_lt h15]) s1
    exact ⟨u, j, a1, a2, a3, a4, .inl (by rw [a5]; exact ⟨by decide, by decide, by omega⟩), a6, a7, by rw [a5, h]; decide, a8⟩
  · obtain ⟨u, j, a1, a2, a3, a4, a5, a6, a7, a8⟩ := key (p := 763) (s := 739) (s' := 759) (.tail _ (.head _)) h rfl s4 (by rw [h2]; decide) (by decide) (by decide) (by decide) (fun u j h => by unfold plc; rw [h]; rfl) (fun u j h => (pool_low j h).2) (fun m hm q hq e => by
      simp only [wordQ, Term.eval, rowQ_eval (v := 6012) e hq, hln m hm, op_and, op_add, op_mul, op_shl _ _ _ (show 2 ≤ 32 by decide) (show 2 < 2 ^ 32 by decide), op_shr _ _ _ (show 5 ≤ 32 by decide) (show 5 < 2 ^ 32 by decide)]
      rw [bits_add _ h32 _ (Nat.mod_lt _ (by decide))]) s2
    exact ⟨u, j, a1, a2, a3, a4, .inr (by rw [a5]; exact ⟨by decide, by decide, by omega⟩), a6, a7, by rw [a5, h]; decide, a8⟩
end World
end Lachesis.MegaMoe
#print axioms Lachesis.MegaMoe.World.scale_put
