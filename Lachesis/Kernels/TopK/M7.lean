import Kernels.TopK.M6b

/-! # The radix rounds: trees and counts -/

namespace Lachesis.TopK
open Front
variable {k : KLaunch} {d : KDecoded}

/-- The memory as always, and the row's output and workspace as in `W`. -/
structure Kept (k : KLaunch) (d : KDecoded) (ρ c : Nat) (W M : Mem) : Prop extends Mid k d ρ c M where
  out : ∀ l, Mine k ρ l → M l = W l

/-- **One phase that stores in shared memory only.** -/
theorem Solo.phaseK (h : Setup k d) {ρ : Nat} (hρ : ρ < rows k) {W M : Mem} {R : Nat → Loc → Prop} {A : Loc → Prop} {B n b : Nat} {Ts : Nat → Tree} (P : Nat → List Eff → Tree → Prop) (hM : Kept k d ρ (blk h hρ 0) W M) (hA : ∀ l, A l → Own0 k ρ (blk h hρ 0) l ∧ ∀ t < 1024, ¬R t l)
    (free : ∀ t < 1024, Free (env k d (th h (blk h hρ 0) t)) (mem0 k d) (Given k) (R t) A [] (0 + 1024 * 0) 0 (Ts t))
    (run : ∀ w < 32, Ww (fun q => env k d (th h (blk h hρ 0) q)) M (fun t l => Rd0 k ρ (blk h hρ 0) l ∧ (true = true → b ≤ 1 → ¬False) ∧ ¬A l ∧ l ∉ ([] : Fp) ∧ ∀ t' < 1024, t' ≠ t → ¬R t' l) w (fun es Ts => ∀ q < 32, P (32 * w + q) (es (32 * w + q)) (Ts (32 * w + q))) B (fun _ => []) Ts)
    (own : ∀ t < 1024, ∀ es T, P t es T → ∀ x ∈ es, Wordy x ∧ ∀ l ∈ x.locs, ∃ o, l ∈ wd (blk h hρ 0) o)
    (agree : ∀ (es : Nat → List Eff) (fin : Fp → Nat) (Ts' : Nat → Tree), (∀ t < 1024, P t (es t) (Ts' t)) → Linear M es fin → (∀ t < 1024, ∀ t' < 1024, t ≠ t' → ∀ x ∈ es t, ∀ y ∈ es t', Agree x y) ∧ ∀ t < 1024, (es t).Pairwise Agree)
    (next : ∀ (es : Nat → List Eff) (fin : Fp → Nat) (Ts' : Nat → Tree) (M' : Mem), (∀ t < 1024, P t (es t) (Ts' t)) → Linear M es fin → Kept k d ρ (blk h hρ 0) W M' → (∀ l, ¬Wrote es l → M' l = M l) →
      (∀ t < 1024, ∀ fp v, .put fp v ∈ es t → ∀ i l, fp[i]? = some l → M' l = .num (v / 256 ^ i % 256)) →
      (∀ t < 1024, ∀ fp op a v, .tick fp op a v ∈ es t → ∀ i l, fp[i]? = some l → M' l = .num (fin fp / 256 ^ i % 256)) →
      (∀ t < 1024, Ts' t = .done) ∧ Won k d ρ M' ∨ (∃ s, ∀ t < 1024, ∃ K, Ts' t = .act (.bar s) K) ∧ ∀ Ts'', (∀ t < 1024, Ts'' t = (Ts' t).next []) → Solo h hρ B n (b + 1) M' Ts'') :
    Solo h hρ B (n + 1) b M Ts :=
  Solo.phase h hρ P hM.toMid hA free run (fun t ht es T hP x hx => ⟨(own t ht es T hP x hx).1, fun l hl => wd_own ((own t ht es T hP x hx).2 l hl).choose_spec⟩) agree
    fun es fin Ts' M' hP hL hM' hs => next es fin Ts' M' hP hL ⟨hM', fun l hl => (hs l fun ⟨t, ht, x, hx, hl'⟩ => by
      obtain ⟨o, ho⟩ := (own t ht _ _ (hP t ht) x hx).2 l hl'
      obtain ⟨_, _, e⟩ := mine_heap h hl; obtain ⟨_, _, e'⟩ := wd_mem.1 ho; rw [e'] at e; cases e).trans (hM.out l hl)⟩ hs

/-- The candidates by place: index, key, whether still in question. Thread `q` holds places `q` and `q + 1024`. -/
structure Cand where
  (id ke ac : Nat → Nat)

/-- What a round goes by: the output's places filled; the first and last byte in question, and the way still to go to the last; the byte's shift; how many are still to be chosen. -/
structure Rou where
  (a fb lb r s m : Nat)

section
variable {t : Thread k}

noncomputable def hd (t : Thread k) (F n : Nat) (C : Cand) (q : Nat) (S : Rou) : Tree := T1521 (t := t) F n S.a (C.ac q) (C.id q) (C.ke q) (C.ac (q + 1024)) (C.id (q + 1024)) (C.ke (q + 1024)) S.fb S.lb S.r S.s S.m
noncomputable def t1525 (t : Thread k) (F n : Nat) (C : Cand) (q : Nat) (S : Rou) : Tree := T1525 (t := t) F (T1521 (t := t) F n) S.a (C.ac q) (C.id q) (C.ke q) (C.ac (q + 1024)) (C.id (q + 1024)) (C.ke (q + 1024)) S.fb S.lb S.r S.s S.m (ad S.s 24)
theorem hd_succ (F n : Nat) (C : Cand) (q : Nat) (S : Rou) : hd t F (n + 1) C q S = .tau (br (v1140 k t) (.act (.st (.sp .shared) 4 (dis 32 (v1135 k t) 144) [0]) fun _ => t1525 t F n C q S) (t1525 t F n C q S)) := rfl

abbrev fl (x : Nat) : Nat := AluOp.apply (.and 16) [x, 255]
abbrev eq16 (x : Nat) : Nat := AluOp.apply (.setp .eq 16 false) [x, 0]
abbrev digA (b K s : Nat) : Nat := dis 32 (AluOp.apply (.add 32) [b, AluOp.apply (.and 32) [AluOp.apply (.shl 32) [AluOp.apply (.shr 32 false) [K, s], 2], 1020]]) 144
abbrev dig (K s : Nat) : Nat := AluOp.apply (.and 32) [AluOp.apply (.shr 32 false) [K, s], 255]

noncomputable def t1544 (t : Thread k) (F n : Nat) (C : Cand) (q : Nat) (S : Rou) : Tree := T1544 (t := t) F (T1521 (t := t) F n) S.a (C.id q) (C.ke q) (C.id (q + 1024)) (C.ke (q + 1024)) S.fb S.lb S.r S.s S.m (ad S.s 24) (fl (C.ac q)) (fl (C.ac (q + 1024)))
theorem t1525_next (F n : Nat) (C : Cand) (q : Nat) (S : Rou) : (t1525 t F n C q S).next [] =
    br (eq16 (fl (C.ac q))) (bump (digA (v50 k t) (C.ke q) (ad S.s 24)) (br (eq16 (fl (C.ac (q + 1024)))) (bump (digA (v50 k t) (C.ke (q + 1024)) (ad S.s 24)) (t1544 t F n C q S)) (t1544 t F n C q S)))
      (br (eq16 (fl (C.ac (q + 1024)))) (bump (digA (v50 k t) (C.ke (q + 1024)) (ad S.s 24)) (t1544 t F n C q S)) (t1544 t F n C q S)) := by
  unfold t1525 T1525; rfl

noncomputable def t1572 (t : Thread k) (F n : Nat) (C : Cand) (q : Nat) (S : Rou) (c : Nat) : Tree := T1572 (t := t) F (T1521 (t := t) F n) S.a (C.id q) (C.ke q) (C.id (q + 1024)) (C.ke (q + 1024)) S.fb S.lb S.r S.s S.m (ad S.s 24) (fl (C.ac q)) (fl (C.ac (q + 1024))) c
theorem t1544_next (F n : Nat) (C : Cand) (q : Nat) (S : Rou) : (t1544 t F n C q S).next [] =
    br (v1140 k t) (.act (.ld (.sp .shared) 4 1 (dis 32 (v1135 k t) 144)) fun a =>
      sc 3255 1 (t.2.val % 32) (v393 k t) (a.getD 0 0) fun x1 => sc 3258 2 (t.2.val % 32) (v398 k t) x1 fun x2 => sc 3261 4 (t.2.val % 32) (v403 k t) x2 fun x3 => sc 3264 8 (t.2.val % 32) (v408 k t) x3 fun x4 => sc 3267 16 (t.2.val % 32) (v413 k t) x4 fun x5 =>
        br (v416 k t) (.act (.st (.sp .shared) 4 (dis 32 (v418 k t) 1168) [x5]) fun _ => t1572 t F n C q S (a.getD 0 0)) (t1572 t F n C q S (a.getD 0 0))) (t1572 t F n C q S 0) := by
  unfold t1544 T1544; rfl

noncomputable def t1612 (t : Thread k) (F n : Nat) (C : Cand) (q : Nat) (S : Rou) : Tree := T1612 (t := t) F (T1521 (t := t) F n) S.a (C.id q) (C.ke q) (C.id (q + 1024)) (C.ke (q + 1024)) S.fb S.lb S.r S.s S.m (ad S.s 24) (fl (C.ac q)) (fl (C.ac (q + 1024)))
noncomputable def t1579 (t : Thread k) (F n : Nat) (C : Cand) (q : Nat) (S : Rou) (c x : Nat) : Tree := .act (.coll 3285 (x % 2 ^ 32) (reduxF (.add 32) 0)) fun a => .act (.coll 3287 (AluOp.apply .selp [x, 0, v423 k t] % 2 ^ 32) (reduxF (.add 32) 0)) fun a_1 =>
      sc 3288 1 (t.2.val % 32) (v393 k t) c fun x1 => sc 3291 2 (t.2.val % 32) (v398 k t) x1 fun x2 => sc 3294 4 (t.2.val % 32) (v403 k t) x2 fun x3 => sc 3297 8 (t.2.val % 32) (v408 k t) x3 fun x4 => sc 3300 16 (t.2.val % 32) (v413 k t) x4 fun x5 =>
        br (AluOp.apply (.or 1) [leU S.m (sb (a.getD 0 0) (ad (a_1.getD 0 0) x5)), AluOp.apply (.setp .lt 32 false) [ad (sb (a.getD 0 0) (ad (a_1.getD 0 0) x5)) c, S.m]])
          (.act (.st (.sp .shared) 4 (win k t + 1408) [v2 k t, sb (a.getD 0 0) (ad (a_1.getD 0 0) x5), sb S.m (sb (a.getD 0 0) (ad (a_1.getD 0 0) x5)), 0]) fun _ => t1612 t F n C q S) (t1612 t F n C q S)
theorem t1572_next (F n : Nat) (C : Cand) (q : Nat) (S : Rou) (c : Nat) : (t1572 t F n C q S c).next [] =
    br (v1140 k t) (br (v1187 k t) (.act (.ld (.sp .shared) 4 1 (dis 32 (v421 k t) 1168)) fun a => t1579 t F n C q S c (a.getD 0 0)) (t1579 t F n C q S c 0)) (t1612 t F n C q S) := by
  unfold t1572 T1572; rfl

/-- A candidate's turn: a higher digit is chosen; the threshold's digit waits, or in the last round takes a place from the end; a lower one is dropped. -/
def turnT (b z a r fa id K s d : Nat) (Y : Nat → Tree) : Tree :=
  br (eq16 fa) (br (leU (dig K s) d) (.act (.atom (.alu (.add 32)) (z + 1280) 1) fun x => outS b id (ad (x.getD 0 0) a) (Y 0))
    (br (AluOp.apply (.or 1) [AluOp.apply (.setp .lt 32 false) [dig K s, d], neU r 0]) (.act (.atom (.alu (.add 32)) (z + 1416) 4294967295) fun x => outS b id (sb 2048 (x.getD 0 0)) (Y 1))
      (Y (AluOp.apply .selp [1, 0, AluOp.apply (.setp .ge 32 false) [dig K s, d]])))) (Y 0)

noncomputable def t1672 (t : Thread k) (F n : Nat) (C : Cand) (q : Nat) (S : Rou) (fA fB up : Nat) : Tree := T1672 (t := t) F (T1521 (t := t) F n) S.a fA (C.id q) (C.ke q) fB (C.id (q + 1024)) (C.ke (q + 1024)) S.fb S.lb S.r S.s S.m up
theorem T1643_eq (F n : Nat) (C : Cand) (q : Nat) (S : Rou) (fA s fB d up : Nat) : T1643 (t := t) F (T1521 (t := t) F n) S.a fA (C.id q) (C.ke q) (C.id (q + 1024)) (C.ke (q + 1024)) S.fb S.lb S.r S.s S.m s fB d up =
    turnT (v41 k t) (win k t) S.a S.r fB (C.id (q + 1024)) (C.ke (q + 1024)) s d fun fB => t1672 t F n C q S fA fB up := by
  unfold turnT
  rw [br_flip]
  unfold T1643; rfl
theorem t1612_next (F n : Nat) (C : Cand) (q : Nat) (S : Rou) : (t1612 t F n C q S).next [] = .act (.ld (.sp .shared) 4 2 (win k t + 1408)) fun a =>
    turnT (v41 k t) (win k t) S.a S.r (fl (C.ac q)) (C.id q) (C.ke q) (ad S.s 24) (a.getD 0 0) fun fA => turnT (v41 k t) (win k t) S.a S.r (fl (C.ac (q + 1024))) (C.id (q + 1024)) (C.ke (q + 1024)) (ad S.s 24) (a.getD 0 0) fun fB => t1672 t F n C q S fA fB (a.getD 1 0) := by
  simp only [← T1643_eq]
  unfold t1612 T1612; rfl

/-- The next round. -/
def Rou.nx (S : Rou) (up : Nat) : Rou := ⟨ad up S.a, ad S.fb 1, S.lb, ad S.r 1, ad S.s 4294967288, sb S.m up⟩
theorem t1672_next (F n : Nat) (C : Cand) (q : Nat) (S : Rou) (fA fB up : Nat) : (t1672 t F n C q S fA fB up).next [] = .act (.st (.sp .shared) 4 (win k t + 1280) [0]) fun _ => .act (.bar 3376) fun _ =>
    br (gtU (ad S.fb 1) S.lb) (T1521 (t := t) F n (S.nx up).a fA (C.id q) (C.ke q) fB (C.id (q + 1024)) (C.ke (q + 1024)) (S.nx up).fb (S.nx up).lb (S.nx up).r (S.nx up).s (S.nx up).m) .done := by
  unfold t1672 T1672; rfl
end

/-! ## Counting the candidates in question by digit -/

theorem dig_eq (K s : Nat) : dig K s = AluOp.apply (.shr 32 false) [K, s] % 256 := by
  unfold dig; rw [a_and, show (255 : Nat) = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; omega
theorem dig_lt (K s : Nat) : dig K s < 256 := by rw [dig_eq]; omega
theorem digA_eq (K s : Nat) : digA 1280 K s = 1280 + (144 + 4 * dig K s) := by
  have h1 : AluOp.apply (.and 32) [AluOp.apply (.shl 32) [AluOp.apply (.shr 32 false) [K, s], 2], 1020] = 4 * dig K s := by
    rw [dig_eq]
    generalize AluOp.apply (.shr 32 false) [K, s] = X
    rw [a_shl, a_and, show Nat.min (2 % 2 ^ 32) 32 = 2 from rfl]
    have : (X * 2 ^ 2 % 2 ^ 32) &&& 1020 = 4 * (X % 256) := by
      have hc : ∀ i < 10, Nat.testBit 1020 i = decide (2 ≤ i) := by decide +kernel
      refine Nat.eq_of_testBit_eq fun i => ?_
      rw [Nat.testBit_and, Nat.testBit_mod_two_pow, Nat.testBit_mul_two_pow, show 4 * (X % 256) = X % 2 ^ 8 * 2 ^ 2 by omega, Nat.testBit_mul_two_pow, Nat.testBit_mod_two_pow]
      by_cases hi : i < 10
      · rw [hc i hi]; by_cases h2 : 2 ≤ i <;> simp [h2, show i < 32 by omega, show i - 2 < 8 ↔ i < 10 by omega, hi]
      · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 1020 < 2 ^ 10 by decide) (Nat.pow_le_pow_right (by decide) (by omega)))]; simp [show ¬i - 2 < 8 by omega]
    rw [this]; omega
  unfold digA
  rw [h1, a_add, Nat.mod_eq_of_lt (by have := dig_lt K s; omega)]
  exact (disp (j := 144) (by have := dig_lt K s; omega)).trans (by omega)
theorem fl_eq {x : Nat} (hx : x ≤ 1) : fl x = x ∧ eq16 x = ind (x = 0) := by
  interval_cases x <;> decide

/-- A sum over the candidates, by threads. -/
def two (f : Nat → Nat) : Nat := ((List.range 1024).map fun q => f q + f (q + 1024)).sum
theorem two_congr {f g : Nat → Nat} (h : ∀ j < 2048, f j = g j) : two f = two g := by
  have : ∀ l : List Nat, (∀ q ∈ l, q < 1024) → (l.map fun q => f q + f (q + 1024)).sum = (l.map fun q => g q + g (q + 1024)).sum := by
    intro l hl
    induction l with
    | nil => rfl
    | cons q l ih =>
      have := hl q (.head _)
      simp only [List.map_cons, List.sum_cons]
      rw [ih fun q hq => hl q (.tail _ hq), h q (by omega), h (q + 1024) (by omega)]
  exact this _ fun q hq => List.mem_range.1 hq
theorem two_add (f g : Nat → Nat) : two (fun j => f j + g j) = two f + two g := by
  unfold two
  induction List.range 1024 with
  | nil => rfl
  | cons q l ih => simp only [List.map_cons, List.sum_cons, ih]; omega
theorem two_mono {f g : Nat → Nat} (h : ∀ j, f j ≤ g j) : two f ≤ two g := by
  unfold two
  induction List.range 1024 with
  | nil => simp
  | cons q l ih => simp only [List.map_cons, List.sum_cons]; have := h q; have := h (q + 1024); omega
theorem two_le {f : Nat → Nat} (h : ∀ j, f j ≤ 1) : two f ≤ 2048 := by
  have : ∀ l : List Nat, (l.map fun q => f q + f (q + 1024)).sum ≤ 2 * l.length := by
    intro l
    induction l with
    | nil => simp
    | cons q l ih => simp only [List.map_cons, List.sum_cons, List.length_cons]; have := h q; have := h (q + 1024); omega
  exact (this _).trans (by rw [List.length_range])

/-- How many in question have the digit `b`; a digit below `n`; how many there are. -/
def cntD (C : Cand) (s b : Nat) : Nat := two fun j => if C.ac j = 1 ∧ dig (C.ke j) s = b then 1 else 0
def cumD (C : Cand) (s n : Nat) : Nat := two fun j => if C.ac j = 1 ∧ dig (C.ke j) s < n then 1 else 0
def allD (C : Cand) : Nat := two fun j => if C.ac j = 1 then 1 else 0
theorem cumD_zero (C : Cand) (s : Nat) : cumD C s 0 = 0 := by
  have : ∀ l : List Nat, (l.map fun q => (if C.ac q = 1 ∧ dig (C.ke q) s < 0 then 1 else 0) + if C.ac (q + 1024) = 1 ∧ dig (C.ke (q + 1024)) s < 0 then 1 else 0).sum = 0 := by
    intro l
    simp only [Nat.not_lt_zero, and_false, ↓reduceIte, Nat.add_zero]
    induction l with
    | nil => rfl
    | cons q l ih => simp only [List.map_cons, List.sum_cons, ih]
  exact this _
theorem cumD_succ (C : Cand) (s n : Nat) : cumD C s (n + 1) = cumD C s n + cntD C s n := by
  unfold cumD cntD; rw [← two_add]
  congr 1; funext j
  split <;> split <;> split <;> omega
theorem cumD_mono (C : Cand) (s : Nat) {m n : Nat} (h : m ≤ n) : cumD C s m ≤ cumD C s n := two_mono fun j => by split <;> split <;> omega
theorem cumD_all (C : Cand) (s : Nat) {n : Nat} (hn : 256 ≤ n) : cumD C s n = allD C := two_congr fun j _ => by
  have := dig_lt (C.ke j) s; simp only [show dig (C.ke j) s < n by omega, and_true]
theorem allD_le (C : Cand) : allD C ≤ 2048 := two_le fun j => by split <;> omega
theorem cumD_le (C : Cand) (s n : Nat) : cumD C s n ≤ allD C := two_mono fun j => by split <;> split <;> omega
end Lachesis.TopK
