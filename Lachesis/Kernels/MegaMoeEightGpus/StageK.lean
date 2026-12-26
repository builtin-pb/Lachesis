import Kernels.MegaMoeEightGpus.StageG
import Kernels.MegaMoeEightGpus.StageV

/-! # The accumulators' words: the numbers of their rounds, and their records -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World Exec.Ring2

set_option maxRecDepth 100000

/-! ## A loop's count of its rounds, up to a multiple of 4 -/

/-- Number `v` of head `H` begins at 0 and grows by 1. -/
def growOk (H v : Nat) (fr D : List (Nat × Nat)) : Bool := (match headOfVar v with | some q => Nat.beq q H | none => false) && Nat.ble 100000 v && (predT H).all fun p => (within fr p && sets p H v (.lit 0)) || (within D p && sets p H v (.binary (.add 32) (.var v) (.lit 1)))
theorem grow_la : growOk 1216 117153 laL.fr laL.D = true := by decide +kernel
theorem grow_mm : growOk 2094 129187 mmL.fr mmL.D = true := by decide +kernel
theorem grow_ep : growOk 3428 144545 epL.fr epL.D = true := by decide +kernel

variable {k : Job} {C : Calls} {W : World k C}
namespace World

theorem grows {L : Lp} (o : L.Ok) {v : Nat} (ok : growOk L.H v L.fr L.D = true) {t : Thread k} : ∀ {i}, i ≤ (W.runs t).length → W.pc t i = L.H → W.ρ t i v % 4 = cnt (W.st t) L.H i % 4 := by
  have T := W.way t
  unfold growOk at ok
  simp only [Bool.and_eq_true, ble_dec, decide_eq_true_eq] at ok
  obtain ⟨⟨h1, hv⟩, h3⟩ := ok
  have h1 : headOfVar v = some L.H := by split at h1 <;> [(rename_i q hq; rw [Nat.beq_eq] at h1; rw [hq, h1]); cases h1]
  obtain ⟨H0, hc, hl, -⟩ := o.hH
  intro i hi hp
  refine T.loop H0 (fun n i => W.ρ t i v % 4 = n % 4) ?_ ?_ hc hl hi hp <;> clear hi hp i
  · intro i hi hp h1' h2
    have := List.all_eq_true.1 h3 _ h1'
    rw [Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true] at this
    rcases this with ⟨-, h4⟩ | ⟨h4, -⟩
    · rw [T.set hi rfl hp h4 rfl]; rfl
    · have h5 := T.dom o.hD (i := i) hi.le h4 (T.lt_text (T.came hi (by rw [hp]; exact hl) (by rw [hp]; exact H0)).1 hi)
      simp only [cnt] at h2; omega
  · intro i j hij hi hj hp h1' h2 h4 h5
    have := List.all_eq_true.1 h3 _ h1'
    rw [Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true] at this
    rcases this with ⟨h6, -⟩ | ⟨-, h6⟩
    · exfalso
      obtain ⟨⟨x, y⟩, h7, h8⟩ := List.any_eq_true.1 h6
      simp only [Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq] at h8
      have h9 := List.all_eq_true.1 (List.all_eq_true.1 o.hfr _ h7) ((W.st t i).pc - x) (List.mem_range.2 (by omega))
      rw [show x + ((W.st t i).pc - x) = (W.st t i).pc by omega, Bool.and_eq_true, decide_eq_true_eq, blt_dec, decide_eq_true_eq] at h9
      have h10 := T.pot o.h0 hi.le h9.2 h9.1
      simp [weigh] at h10
      have h11 := T.cnt_mono (K := L.H) hij
      have h12 : cnt (W.st t) L.H (i + 1) = cnt (W.st t) L.H i + if (W.st t i).pc = L.H then 1 else 0 := rfl
      by_cases h : (W.st t i).pc = L.H
      · rw [h] at h6; rw [o.hfH] at h6; cases h6
      · rw [ite_eq_right h] at h12; omega
    · rw [T.set hi rfl hp h6 (by simp [late, ble_dec, hv])]
      simp only [Term.eval, op_add, T.same h1 hv hij hi.le h4]
      omega

/-- The count anywhere in the loop. -/
theorem grown {L : Lp} (o : L.Ok) {v : Nat} (ok : growOk L.H v L.fr L.D = true) {p : Nat} (hD : within L.D p = true) {x : Int} (hl : tab L.lK p = some x) (hp : p < tlen) {t : Thread k} {i : Nat} (hi : i ≤ (W.runs t).length) (hpc : W.pc t i = p) :
    ∃ n : Nat, (cnt (W.st t) L.K i : Int) = n + 1 + x ∧ W.ρ t i v % 4 = n % 4 := by
  have T := W.way t
  obtain ⟨n, hn, h2, -, -⟩ := o.round hD hl hp hi hpc
  refine ⟨n, h2, ?_⟩
  obtain ⟨j, h3, h4, h5, h6⟩ := T.last_visit hn
  have hv : headOfVar v = some L.H ∧ 100000 ≤ v := by
    unfold growOk at ok
    simp only [Bool.and_eq_true, ble_dec, decide_eq_true_eq] at ok
    have h1 := ok.1.1
    exact ⟨by split at h1 <;> [(rename_i q hq; rw [Nat.beq_eq] at h1; rw [hq, h1]); cases h1], ok.1.2⟩
  have hne : p ≠ L.H := by rintro rfl; exact absurd hD (by rw [o.hDH]; decide)
  rw [T.same hv.1 hv.2 h3.le hi fun m h9 h10 h11 => by
    rcases Nat.lt_or_ge m i with h12 | h12
    · exact h6 m h9 h12 h11
    · obtain rfl : m = i := by omega
      exact hne (hpc.symm.trans h11)]
  rw [grows o ok (by omega) h4, h5]
end World

/-! ## The operands -/

/-- An accumulator's word: at place `b`, by the count `v` of rounds, or by its complement. -/
def accT (neg : Bool) (b v : Nat) : Term :=
  let x := Term.binary (.shl 32) (.var v) (.lit 3)
  .binary (.add 32) (.binary (.add 32) (.unary .mov (.disp (.var 4) 64 1024)) (.binary (.and 32) (bif neg then .unary (.not 32) x else x) (.lit 8))) (.lit b)
def dropDisp : Term → Term | .disp x 32 0 => x | t => t
/-- The lines at an accumulator's word, but for the epilogue's: how the word is named. -/
def accL : List (Nat × Bool × Nat × Nat) := [(3458, false, 229568, 144545), (2138, false, 229584, 129187), (2389, true, 229584, 129187), (1442, false, 229568, 117153), (2364, false, 229568, 129187)]
theorem accL_ok : (accL.all fun (p, neg, b, v) => (wordOf (line p).2).any fun a => (rd (bankAt p) a).any fun t => sameT (strip (dropDisp t)) (strip (accT neg b v)) && match t with | .disp _ 32 0 => true | _ => false) = true := by decide +kernel

/-- The phases that the waits ask for. -/
def accAsk : List (Nat × Term) := [(3458, .binary (.and 32) (.binary (.shr 32 false) (.var 144545) (.lit 1)) (.lit 1)), (2138, .binary (.and 32) (.unary (.not 32) (.binary (.shr 32 false) (.var 129187) (.lit 1))) (.lit 1)),
  (2389, .binary (.and 32) (.binary (.shr 32 false) (.binary (.add 32) (.var 129187) (.lit 4294967295)) (.lit 1)) (.lit 1))]
theorem accAsk_ok : (accAsk.all fun (p, T) => (askOf (line p).2).any fun a => (rd (bankAt p) a).any fun t => sameT (strip t) T) = true := by decide +kernel

/-- Each line's loop, and the number that counts its rounds. -/
def accLp : List (Nat × Nat × World.Lp) := [(3458, 144545, epL), (2138, 129187, mmL), (2389, 129187, mmL), (2364, 129187, mmL), (1442, 117153, laL)] ++ backL.map fun p => (p, 144545, epL)
theorem accLp_ok : (accLp.all fun (p, v, L) => Nat.ble 24 p && Nat.blt p 6503 && decide (tab L.lK p = some 0) && within L.D p && (List.range 16).all fun w => (List.range 2).all fun r => !(roleAt p).testBit (2 * w + r) || (Nat.beq (lpOf w r).K L.K && Nat.ble 4 w && bif Nat.beq L.K 3436 then Nat.ble 8 w else bif Nat.beq L.K 2099 then Nat.beq w 6 && Nat.beq r 0 else Nat.beq w 4)) = true := by decide +kernel

theorem not32 (x : Nat) : AluOp.apply (.not 32) [x] = 2 ^ 32 - 1 - x % 2 ^ 32 := rfl
theorem and_one (x : Nat) : AluOp.apply (.and 32) [x, 1] = x % 2 := by rw [op_and, Nat.and_one_is_mod]; omega

namespace World
theorem acc_role {p v : Nat} {L : Lp} (hx : (p, v, L) ∈ accLp) {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hpc : W.pc t i = p) :
    (24 ≤ p ∧ p < 6503) ∧ tab L.lK p = some 0 ∧ (lp t).K = L.K ∧ 4 ≤ wp t ∧ (L.K = 3436 → 8 ≤ wp t) ∧ (L.K = 2099 → wp t = 6 ∧ rk t = 0) ∧ (L.K = 1221 → wp t = 4) := by
  have h := List.all_eq_true.1 accLp_ok _ hx
  simp only [Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  have h6 := List.all_eq_true.1 (List.all_eq_true.1 h5 (wp t) (List.mem_range.2 (W.wp_lt t))) (rk t) (List.mem_range.2 (rk_lt t))
  have h7 := role hi hp (by rw [hpc]; exact ⟨h1, h2⟩)
  rw [hpc] at h7
  rw [h7, Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.and_eq_true, Nat.beq_eq, decide_eq_true_eq] at h6
  obtain ⟨⟨h8, h9⟩, h10⟩ := h6
  refine ⟨⟨h1, h2⟩, h3, h8, h9, fun e => ?_, fun e => ?_, fun e => ?_⟩ <;> rw [e] at h10 <;> simpa [ble_dec] using h10

/-- **What a loop's count says at these lines**: `n + 1` rounds have begun, and the number is `n`, up to a multiple of 4. -/
theorem acc_count {p v : Nat} {L : Lp} (hx : (p, v, L) ∈ accLp) {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hpc : W.pc t i = p) : ∃ n, rnd W t i = n + 1 ∧ W.ρ t i v % 4 = n % 4 := by
  have h := List.all_eq_true.1 accLp_ok _ hx
  simp only [Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨-, h2⟩, h3⟩, h4⟩, -⟩ := h
  obtain ⟨-, -, hK, -⟩ := acc_role hx hi hp hpc
  have hL : L.Ok ∧ growOk L.H v L.fr L.D = true := by
    simp only [accLp, backL, List.map_cons, List.map_nil, List.mem_append, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hx
    rcases hx with (⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩) | ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩
    all_goals first | exact ⟨ep_ok, grow_ep⟩ | exact ⟨mm_ok, grow_mm⟩ | exact ⟨la_ok, grow_la⟩
  obtain ⟨n, h5, h6⟩ := grown hL.1 hL.2 h4 h3 h2 hi.le hpc
  exact ⟨n, by unfold rnd; rw [hK]; omega, h6⟩

/-- **Which accumulator's word a line is at.** -/
theorem acc_place {p b v : Nat} {neg : Bool} (hx : (p, neg, b, v) ∈ accL) {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hpc : W.pc t i = p) :
    ∃ a, wordOf (line p).2 = some a ∧ (W.st t i).val (env k t) a = some (sa (rk t) (b + 8 * ((W.ρ t i v + if neg then 1 else 0) % 2))) := by
  have h := List.all_eq_true.1 accL_ok _ hx
  subst hpc
  simp only at h
  obtain ⟨a, ha, h⟩ := (Option.any_eq_true _ _).1 h
  obtain ⟨T, hT, h⟩ := (Option.any_eq_true _ _).1 h
  have hb : b = 229568 ∨ b = 229584 := (by decide : ∀ x ∈ accL, x.2.2.1 = 229568 ∨ x.2.2.1 = 229584) _ hx
  have h24 : 24 ≤ W.pc t i ∧ W.pc t i < 6503 := (by decide : ∀ x ∈ accL, 24 ≤ x.1 ∧ x.1 < 6503) _ hx
  rw [Bool.and_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  split at h2
  swap
  · cases h2
  rename_i x
  have N := W.nx (List.getElem?_eq_getElem hi)
  refine ⟨a, ha, ?_⟩
  have h4 : W.ρ t i 4 = rk t * 2 ^ 24 := (fit hi.le hp h24).1.base 4 rfl
  have hr := rk_lt t
  have e : x.eval (W.ρ t i) = (accT neg b v).eval (W.ρ t i) := by
    rw [← strip_eval, ← strip_eval _ (accT neg b v)]; exact congrArg _ (sameT_eq h1)
  have e8 : ∀ y, AluOp.apply (.and 32) [y, 8] = 8 * (y / 8 % 2) := op_and8
  rw [rd_ok N.win N.lt32 N.on.2 hT, show (0 : Int) = ((0 : Nat) : Int) from rfl, disp_eval, e]
  unfold accT sa
  congr 1
  cases neg <;> simp only [Bool.cond_true, Bool.cond_false, Term.eval, op_add, op_mov, not32, e8, op_shl _ _ _ (show 3 ≤ 32 by decide) (show 3 < 2 ^ 32 by decide), show (1024 : Int) = ((1024 : Nat) : Int) from rfl, ofInt_add, h4, ite_true, ite_false, Bool.false_eq_true] <;> omega

/-- **Which phase the waits ask for.** -/
theorem acc_ask {p : Nat} {T : Term} (hx : (p, T) ∈ accAsk) {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hpc : W.pc t i = p) :
    ∃ a, askOf (line p).2 = some a ∧ (W.st t i).val (env k t) a = some (T.eval (W.ρ t i)) := by
  have h := List.all_eq_true.1 accAsk_ok _ hx
  subst hpc
  simp only at h
  obtain ⟨a, ha, h⟩ := (Option.any_eq_true _ _).1 h
  obtain ⟨T', hT, h⟩ := (Option.any_eq_true _ _).1 h
  have N := W.nx (List.getElem?_eq_getElem hi)
  exact ⟨a, ha, by rw [rd_ok N.win N.lt32 N.on.2 hT, ← strip_eval, sameT_eq h]⟩

theorem acc_wait_rec {p x x' : Nat} {o : Rd} {sc : Scope} {a q : Src Nat} {hint : Option (Src Nat)} (hl : line p = (none, .waitLoop o sc x a .parity q [] x' false hint)) {t : Thread k} {i w m : Nat} (hi : i < (W.runs t).length) (hpc : W.pc t i = p) {rc : Rec} (hr : (W.runs t)[i]? = some rc) (hv : Valid (env k t) (W.st t i) rc (W.st t (i + 1)))
    (h1 : ∃ a, wordOf (line p).2 = some a ∧ (W.st t i).val (env k t) a = some (sa (rk t) w)) (h2 : ∃ a, askOf (line p).2 = some a ∧ ∃ y, (W.st t i).val (env k t) a = some y ∧ y = (m + 1) % 2) (hw : w + 8 ≤ smBytes ∧ w % 8 = 0) :
    ∃ u0 u1, rc = ⟨[[.acc ⟨mb k t.1 w, .read (.strong .relaxed sc) (.test (.parity (m % 2 == 0))) u0⟩], [.acc ⟨mb k t.1 w, .read (.strong o sc) (.wait (.parity (m % 2 == 0))) u1⟩]], []⟩ := by
  obtain ⟨a', h3, h4⟩ := h1
  obtain ⟨q', h5, y, h6, h7⟩ := h2
  rw [hl] at h3 h5
  obtain rfl : a = a' := Option.some.inj h3
  obtain rfl : q = q' := Option.some.inj h5
  obtain ⟨v, l, vq, u0, u1, g1, g2, g3, g4⟩ := (W.nx hr).rec_wait ((congrArg line hpc).trans hl) hv
  rw [h4] at g1; cases g1
  rw [h6] at g3; cases g3
  rw [mb_own W.set t hw.1 hw.2] at g2; cases g2
  refine ⟨u0, u1, ?_⟩
  have : Phase.parity.odd y = (m % 2 == 0) := by
    rw [h7]
    have := Nat.mod_two_eq_zero_or_one m
    rw [Bool.eq_iff_iff]; simp [Phase.odd]; omega
  rw [g4, this]

theorem _root_.Lachesis.MegaMoeEightGpus.acc_waits_ok : (accAsk.all fun (p, _) => accL.any (fun y => Nat.beq y.1 p && (Nat.beq y.2.2.1 229568 || Nat.beq y.2.2.1 229584)) && match line p with
    | (none, .waitLoop _ _ x _ .parity _ [] x' false _) => Nat.beq x x'
    | _ => false) = true := by decide +kernel
/-- **A wait for an accumulator has a step**, whatever it reads. -/
theorem acc_steps {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (h : W.pc t i ∈ [3458, 2138, 2389]) : Valid (env k t) (W.st t i) (W.runs t)[i] (W.st t (i + 1)) := by
  obtain ⟨⟨p, T⟩, h1, h2⟩ := (by decide : ∀ p ∈ [3458, 2138, 2389], ∃ y ∈ accAsk, y.1 = p) _ h
  simp only at h2
  have h3 := List.all_eq_true.1 acc_waits_ok _ h1
  rw [Bool.and_eq_true] at h3
  obtain ⟨⟨p', neg, b, v⟩, h4, h5⟩ := List.any_eq_true.1 h3.1
  simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq] at h5
  obtain ⟨rfl, h5⟩ := h5
  obtain ⟨a, h6, h7⟩ := acc_place h4 hi hp h2.symm
  obtain ⟨q, h8, h9⟩ := acc_ask h1 hi h2.symm
  have h3 := h3.2
  split at h3
  swap
  · cases h3
  rename_i o sc x a' q' x' hint hl
  rw [hl] at h6 h8
  obtain rfl : a' = a := Option.some.inj h6
  obtain rfl : q' = q := Option.some.inj h8
  rw [Nat.beq_eq] at h3; subst h3
  exact (W.nx (List.getElem?_eq_getElem hi)).wait_valid ((congrArg line h2.symm).trans hl) h7 (mb_own W.set t (by unfold smBytes; omega) (by omega)) h9

/-- **The waits for an accumulator**: the epilogue's in round `n`, for the `n / 2 + 1`-th time that it is full; the matrix unit's before round `n`, for the `n / 2`-th that it is empty again. -/
theorem acc_wait {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) {rc : Rec} (hr : (W.runs t)[i]? = some rc) (hv : Valid (env k t) (W.st t i) rc (W.st t (i + 1))) :
    (W.pc t i = 3458 → ∃ n u0 u1, rnd W t i = n + 1 ∧ rc = ⟨[[.acc ⟨mb k t.1 (229568 + 8 * (n % 2)), .read (.strong .relaxed .cta) (.test (.parity ((n / 2 + 1) % 2 == 0))) u0⟩], [.acc ⟨mb k t.1 (229568 + 8 * (n % 2)), .read (.strong .acquire .cta) (.wait (.parity ((n / 2 + 1) % 2 == 0))) u1⟩]], []⟩) ∧
    (W.pc t i = 2138 ∨ W.pc t i = 2389 → ∃ n u0 u1, (W.pc t i = 2138 ∧ rnd W t i = n + 1 ∨ W.pc t i = 2389 ∧ rnd W t i = n) ∧
      rc = ⟨[[.acc ⟨mb k t.1 (229584 + 8 * (n % 2)), .read (.strong .relaxed .cluster) (.test (.parity (n / 2 % 2 == 0))) u0⟩], [.acc ⟨mb k t.1 (229584 + 8 * (n % 2)), .read (.strong .relaxed .cluster) (.wait (.parity (n / 2 % 2 == 0))) u1⟩]], []⟩) := by
  have sm : smBytes = 229764 := rfl
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨n, h1, h2⟩ := acc_count (p := 3458) (.head _) hi hp h
    obtain ⟨a, h3, h4⟩ := acc_place (p := 3458) (.head _) hi hp h
    obtain ⟨a', h5, h6⟩ := acc_ask (p := 3458) (.head _) hi h
    simp only [Bool.false_eq_true, ite_false, Nat.add_zero] at h4
    rw [show W.ρ t i 144545 % 2 = n % 2 by omega] at h4
    simp only [Term.eval, and_one, op_shr _ _ _ (show 1 ≤ 32 by decide) (show 1 < 2 ^ 32 by decide)] at h6
    obtain ⟨u0, u1, h7⟩ := acc_wait_rec (p := 3458) (m := n / 2 + 1) (o := .acquire) (sc := .cta) rfl hi h hr hv ⟨a, h3, h4⟩ ⟨a', h5, _, h6, by omega⟩ (by omega)
    exact ⟨n, u0, u1, h1, h7⟩
  · rcases h with h | h
    · obtain ⟨n, h1, h2⟩ := acc_count (p := 2138) (.tail _ (.head _)) hi hp h
      obtain ⟨a, h3, h4⟩ := acc_place (p := 2138) (.tail _ (.head _)) hi hp h
      obtain ⟨a', h5, h6⟩ := acc_ask (p := 2138) (.tail _ (.head _)) hi h
      simp only [Bool.false_eq_true, ite_false, Nat.add_zero] at h4
      rw [show W.ρ t i 129187 % 2 = n % 2 by omega] at h4
      simp only [Term.eval, and_one, not32, op_shr _ _ _ (show 1 ≤ 32 by decide) (show 1 < 2 ^ 32 by decide)] at h6
      obtain ⟨u0, u1, h7⟩ := acc_wait_rec (p := 2138) (m := n / 2) (o := .relaxed) (sc := .cluster) rfl hi h hr hv ⟨a, h3, h4⟩ ⟨a', h5, _, h6, by omega⟩ (by omega)
      exact ⟨n, u0, u1, .inl ⟨h, h1⟩, h7⟩
    · obtain ⟨n, h1, h2⟩ := acc_count (p := 2389) (.tail _ (.tail _ (.head _))) hi hp h
      obtain ⟨a, h3, h4⟩ := acc_place (p := 2389) (.tail _ (.tail _ (.head _))) hi hp h
      obtain ⟨a', h5, h6⟩ := acc_ask (p := 2389) (.tail _ (.tail _ (.head _))) hi h
      simp only [ite_true] at h4
      rw [show (W.ρ t i 129187 + 1) % 2 = (n + 1) % 2 by omega] at h4
      simp only [Term.eval, and_one, op_add, op_shr _ _ _ (show 1 ≤ 32 by decide) (show 1 < 2 ^ 32 by decide)] at h6
      obtain ⟨u0, u1, h7⟩ := acc_wait_rec (p := 2389) (m := (n + 1) / 2) (o := .relaxed) (sc := .cluster) rfl hi h hr hv ⟨a, h3, h4⟩ ⟨a', h5, _, h6, by omega⟩ (by omega)
      exact ⟨n + 1, u0, u1, .inr ⟨h, h1⟩, h7⟩
end World
end Lachesis.MegaMoeEightGpus
