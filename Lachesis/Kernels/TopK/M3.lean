import Kernels.TopK.Count

/-! # The histogram's prefix sums, warp by warp -/

namespace Lachesis.TopK
open Front
variable {k : KLaunch} {d : KDecoded}

/-! ## Warp-wide lines -/

theorem shfl_up {q δ s w : Nat} {arg : Nat → Nat} (hq : q < 32) (hδ : δ ∈ [1, 2, 4, 8, 16]) : shflF .up q δ 0 (offers s w arg) = some (arg (32 * w + if q < δ then q else q - δ)) := by
  have h1 : ∀ q < 32, ∀ δ ∈ [1, 2, 4, 8, 16], (shflSrc .up q δ 0).1 = if q < δ then q else q - δ := by decide +kernel
  have h2 : (if q < δ then q else q - δ) < 32 := by split <;> omega
  unfold shflF offers
  simp only [Option.map_some, h1 q hq δ hδ, Nat.mod_eq_of_lt h2]

theorem foldl_add (l : List Nat) (e : Nat) (he : e < 2 ^ 32) : l.foldl (fun a y => AluOp.apply (.add 32) [a, y]) e = (e + l.sum) % 2 ^ 32 := by
  induction l generalizing e with
  | nil => exact (Nat.mod_eq_of_lt he).symm
  | cons y l ih =>
    rw [List.foldl_cons, a_add, ih _ (Nat.mod_lt _ (by decide)), List.sum_cons]; omega
theorem redux_add {s w : Nat} {arg : Nat → Nat} : reduxF (.add 32) 0 (offers s w arg) = some (((List.range 32).map fun q => arg (32 * w + q)).sum % 2 ^ 32) := by
  unfold reduxF reduxOf offers
  rw [foldl_add _ _ (by decide), Nat.zero_add]
  congr 3

/-- One step of a scan: the sum so far of the lane `δ` before is added, where there is one. -/
def sc (site δ lane v x : Nat) (K : Nat → Tree) : Tree := .act (.coll site (x % 2 ^ 32) (shflF .up lane δ 0)) fun a => K (AluOp.apply (.add 32) [AluOp.apply .selp [0, a.getD 0 0, v], x])

theorem Ww.scan {e : Nat → Env Reg Loc} {M : Mem} {rd : Nat → Loc → Prop} {w n site δ : Nat} {Q : (Nat → List Eff) → (Nat → Tree) → Prop} {es : Nat → List Eff} {Ts : Nat → Tree} {v x : Nat → Nat} {K : Nat → Nat → Tree}
    (hδ : δ ∈ [1, 2, 4, 8, 16]) (hT : ∀ q < 32, Ts (32 * w + q) = sc site δ q (v q) (x q) (K q)) (hv : ∀ q < 32, v q = ind (q < δ)) (hx : ∀ q < 32, x q < 2 ^ 32)
    (h : ∀ Ts', (∀ q < 32, Ts' (32 * w + q) = K q ((x q + if q < δ then 0 else x (q - δ)) % 2 ^ 32)) → Ww e M rd w Q n es Ts') : Ww e M rd w Q (n + 1) es Ts := by
  refine .coll (s := site) (arg := fun t => x (t - 32 * w) % 2 ^ 32) (f := fun q => shflF .up q δ 0) (K := fun t a => K (t - 32 * w) (AluOp.apply (.add 32) [AluOp.apply .selp [0, a.getD 0 0, v (t - 32 * w)], x (t - 32 * w)])) (x := fun t => x (if t - 32 * w < δ then t - 32 * w else t - 32 * w - δ) % 2 ^ 32)
    (fun q hq => by rw [hT q hq]; simp only [sc, Nat.add_sub_cancel_left]) (fun q hq => ?_) fun Ts' hT' => h Ts' fun q hq => ?_
  · rw [shfl_up hq hδ]; simp only [Nat.add_sub_cancel_left]
  · rw [hT' q hq]
    simp only [Nat.add_sub_cancel_left, List.getD_cons_zero, hv q hq, a_sel_ind]
    congr 1
    rw [a_add]
    split
    · rw [Nat.zero_add, Nat.add_zero]
    · rw [Nat.mod_eq_of_lt (hx (q - δ) (by omega)), Nat.add_comm]

/-! ## The phase's tree -/

/-- What a thread keeps from here on: the row's length, its registers, the first pair's keys. -/
structure Kp where
  (F L : Nat) (R : Nat → Nat)
noncomputable def T488' {t : Thread k} (p : Kp) (d0 d1 d2 d3 s : Nat) : Tree :=
  T488 (t := t) p.F p.L p.L (p.R 3) (p.R 2) (p.R 5) (p.R 4) (p.R 7) (p.R 6) (AluOp.apply (.shl 32) [p.R 0, 16]) (AluOp.apply (.and 32) [p.R 0, 4294901760]) (key (p.R 0)) (AluOp.apply (.shr 32 false) [key (p.R 0), 20]) (AluOp.apply (.shl 32) [p.R 1, 16]) (AluOp.apply (.and 32) [p.R 1, 4294901760])
    (AluOp.apply (.and 32) [AluOp.apply (.shr 32 false) [key (p.R 1), 4], 4095]) (AluOp.apply (.shr 32 false) [key (p.R 1), 20])
    d0 d1 d2 d3 (AluOp.apply (.pack 32) [d2, d3]) (AluOp.apply (.pack 32) [d0, d1]) (AluOp.apply (.add 32) [d1, d0]) (AluOp.apply (.add 32) [d2, AluOp.apply (.add 32) [d1, d0]]) (AluOp.apply (.add 32) [d3, AluOp.apply (.add 32) [d2, AluOp.apply (.add 32) [d1, d0]]]) s

set_option maxRecDepth 100000 in
theorem T450_next {t : Thread k} (F L : Nat) (R : Nat → Nat) : (T450' (t := t) F L L R (key (R 0)) (key (R 1))).next [] =
    .act (.ld (.sp .shared) 4 4 (dis 32 (v378 k t) 288)) fun a =>
      sc 408 1 (t.2.val % 32) (v393 k t) (AluOp.apply (.add 32) [a.getD 3 0, AluOp.apply (.add 32) [a.getD 2 0, AluOp.apply (.add 32) [a.getD 1 0, a.getD 0 0]]]) fun x1 =>
      sc 412 2 (t.2.val % 32) (v398 k t) x1 fun x2 => sc 416 4 (t.2.val % 32) (v403 k t) x2 fun x3 => sc 420 8 (t.2.val % 32) (v408 k t) x3 fun x4 => sc 424 16 (t.2.val % 32) (v413 k t) x4 fun x5 =>
      br (v416 k t) (.act (.st (.sp .shared) 4 (dis 32 (v418 k t) 160) [x5]) fun _ => T488' (t := t) ⟨F, L, R⟩ (a.getD 0 0) (a.getD 1 0) (a.getD 2 0) (a.getD 3 0) x5) (T488' (t := t) ⟨F, L, R⟩ (a.getD 0 0) (a.getD 1 0) (a.getD 2 0) (a.getD 3 0) x5) := by
  unfold T450' T450; rfl

theorem Free.sc {e : Env Reg Loc} {M0 Inp R A x B r site δ lane v y} {K : Nat → Tree} (h : ∀ z, Free e M0 Inp R A x B r (K z)) : Free e M0 Inp R A x B r (sc site δ lane v y K) :=
  .inr (.inl ⟨trivial, fun _ _ => h _⟩)

section
variable (h : Setup k d) {ρ : Nat} (hρ : ρ < rows k)
include h hρ

theorem lane47 {q : Nat} (hq : q < 1024) : v47 k (th h (blk h hρ 0) q) = q % 32 := by
  rw [v47, v2, a_and, show (th h (blk h hρ 0) q).2.val = q from th_val h hq, show 31 = 2 ^ 5 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; omega
theorem warp48 {q : Nat} (hq : q < 1024) : v48 k (th h (blk h hρ 0) q) = q / 32 := by
  rw [v48, v2, a_shr, show (th h (blk h hρ 0) q).2.val = q from th_val h hq, Nat.mod_eq_of_lt (by omega)]
  change q >>> 5 = _; rw [Nat.shiftRight_eq_div_pow]
theorem c_ltu {x y : Nat} (hx : x < 2 ^ 32) (hy : y < 2 ^ 32) : AluOp.apply (.setp .lt 32 false) [x, y] = ind (x < y) := by
  rw [a_ltu, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy]
theorem lanes_v {q : Nat} (hq : q < 1024) : v393 k (th h (blk h hρ 0) q) = ind (q % 32 < 1) ∧ v398 k (th h (blk h hρ 0) q) = ind (q % 32 < 2) ∧ v403 k (th h (blk h hρ 0) q) = ind (q % 32 < 4) ∧
    v408 k (th h (blk h hρ 0) q) = ind (q % 32 < 8) ∧ v413 k (th h (blk h hρ 0) q) = ind (q % 32 < 16) ∧ v416 k (th h (blk h hρ 0) q) = ind (¬q % 32 = 31) := by
  simp only [v393, v398, v403, v408, v413, v416, lane47 h hρ hq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [a_eq]; unfold ind; congr 1; simp; omega
  · exact c_ltu h hρ (by omega) (by omega)
  · exact c_ltu h hρ (by omega) (by omega)
  · exact c_ltu h hρ (by omega) (by omega)
  · exact c_ltu h hρ (by omega) (by omega)
  · rw [a_ne]; unfold ind; congr 1; simp; omega
theorem adr378 {q : Nat} (hq : q < 1024) : dis 32 (v378 k (th h (blk h hρ 0) q)) 288 = 1280 + (288 + 16 * q) := by
  simp only [v378, v50, v376, s54 h, win0 h _ (rk0 h hρ), show (th h (blk h hρ 0) q).2.val = q from th_val h hq, a_shl, a_add, show Nat.min (2 % 2 ^ 32) 32 = 2 from rfl]
  rw [show (0 + 1280 + 4 * q * 2 ^ 2 % 2 ^ 32) % 2 ^ 32 = 1280 + 16 * q by omega]
  exact (disp (j := 288) (by omega)).trans (by omega)
theorem adr418 {q : Nat} (hq : q < 1024) : dis 32 (v418 k (th h (blk h hρ 0) q)) 160 = 1280 + (160 + 4 * (q / 32)) := by
  simp only [v418, v50, v417, warp48 h hρ hq, win0 h _ (rk0 h hρ), a_shl, a_add, show Nat.min (2 % 2 ^ 32) 32 = 2 from rfl]
  rw [show (0 + 1280 + q / 32 * 2 ^ 2 % 2 ^ 32) % 2 ^ 32 = 1280 + 4 * (q / 32) by omega]
  exact (disp (j := 160) (by omega)).trans (by omega)

/-- The memory when each warp's sum is written. -/
structure Summed (k : KLaunch) (d : KDecoded) (ρ c L : Nat) (R : Nat → Nat → Nat) (M : Mem) : Prop extends Counted k d ρ c L R M where
  warp : ∀ w < 32, Holds4 M c (160 + 4 * w) (cum R L (128 * w + 128) - cum R L (128 * w))

/-- The sum of the bins of the last `δ` threads of the warp up to `q`. -/
noncomputable def part (R : Nat → Nat → Nat) (L δ q : Nat) : Nat := cum R L (4 * (q + 1)) - cum R L (4 * max (q + 1 - δ) (32 * (q / 32)))
theorem part_step {R : Nat → Nat → Nat} {L δ w q : Nat} (hL : L ≤ 16384) (hq : q < 32) (hδ : 0 < δ) : (part R L δ (32 * w + q) + if q < δ then 0 else part R L δ (32 * w + (q - δ))) % 2 ^ 32 = part R L (2 * δ) (32 * w + q) := by
  have h1 := cum_le (R := R) hL (4 * (32 * w + q + 1))
  unfold part
  rw [show (32 * w + q) / 32 = w by omega]
  split
  · rw [show max (32 * w + q + 1 - δ) (32 * w) = 32 * w by omega, show max (32 * w + q + 1 - 2 * δ) (32 * w) = 32 * w by omega]; omega
  · rw [show (32 * w + (q - δ)) / 32 = w by omega, show max (32 * w + q + 1 - δ) (32 * w) = 32 * w + q + 1 - δ by omega, show 32 * w + (q - δ) + 1 = 32 * w + q + 1 - δ by omega,
      show max (32 * w + q + 1 - δ - δ) (32 * w) = max (32 * w + q + 1 - 2 * δ) (32 * w) by omega]
    have h2 := cum_mono (R := R) (L := L) (show 4 * (32 * w + q + 1 - δ) ≤ 4 * (32 * w + q + 1) by omega)
    have h3 := cum_mono (R := R) (L := L) (show 4 * max (32 * w + q + 1 - 2 * δ) (32 * w) ≤ 4 * (32 * w + q + 1 - δ) by omega)
    omega

/-- A thread's log and tree at the end of the phase. -/
noncomputable def log3 (c L : Nat) (R : Nat → Nat → Nat) (q : Nat) : List Eff := if q % 32 = 31 then [.put (wd c (160 + 4 * (q / 32))) (part R L 32 q)] else []
noncomputable def tree3 {t : Thread k} (F L : Nat) (R : Nat → Nat → Nat) (q : Nat) : Tree := T488' (t := t) ⟨F, L, R q⟩ (hst R L (4 * q)) (hst R L (4 * q + 1)) (hst R L (4 * q + 2)) (hst R L (4 * q + 3)) (part R L 32 q)

theorem mid3 {n F B L : Nat} {M : Mem} {Ts : Nat → Tree} {R : Nat → Nat → Nat} (hL : L ≤ 16384) (hM : Counted k d ρ (blk h hρ 0) L R M)
    (hT : ∀ q < 1024, Ts q = (T450' (t := th h (blk h hρ 0) q) F L L (R q) (key (R q 0)) (key (R q 1))).next [])
    (next : ∀ M Ts, Summed k d ρ (blk h hρ 0) L R M → (∀ q < 1024, Ts q = (tree3 (t := th h (blk h hρ 0) q) F L R q).next []) → Solo h hρ (B + 25) n 3 M Ts) :
    Solo h hρ (B + 25) (n + 1) 2 M Ts := by
  have hsum (q : Nat) : hst R L (4 * q) + hst R L (4 * q + 1) + hst R L (4 * q + 2) + hst R L (4 * q + 3) = cum R L (4 * (q + 1)) - cum R L (4 * q) ∧ cum R L (4 * q) ≤ cum R L (4 * (q + 1)) := by
    have a1 : cum R L (4 * q + 1) = _ := cum_succ _; have a2 : cum R L (4 * q + 2) = _ := cum_succ (4 * q + 1); have a3 : cum R L (4 * q + 3) = _ := cum_succ (4 * q + 2); have a4 : cum R L (4 * q + 4) = _ := cum_succ (4 * q + 3)
    rw [show 4 * (q + 1) = 4 * q + 4 by omega]; omega
  have hp32 (q δ : Nat) : part R L δ q < 2 ^ 32 := by have := cum_le (R := R) hL (4 * (q + 1)); unfold part; omega
  refine Solo.phase h hρ (R := fun q l => q % 32 = 31 ∧ l ∈ wd (blk h hρ 0) (160 + 4 * (q / 32))) (A := fun _ => False) (B := B + 25)
    (fun q es T => es = log3 (blk h hρ 0) L R q ∧ T = tree3 (t := th h (blk h hρ 0) q) F L R q) hM.toMid (fun _ h => h.elim) (fun q hq => ?_) (fun w hw => ?_) ?_ (fun es fin Ts' hP _ => ?_) fun es fin Ts' M' hP hf hM' hs hput htick => ?_
  · rw [hT q hq, T450_next]
    refine .inr (.inl ⟨trivial, fun a _ => Free.sc fun _ => Free.sc fun _ => Free.sc fun _ => Free.sc fun _ => Free.sc fun _ => Free.br' (fun hb => ?_) fun _ => id488 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _⟩)
    rw [(lanes_v h hρ hq).2.2.2.2.2, ind_eq, not_not] at hb
    refine Free.st' (st_into h hρ (adr418 h hρ hq) (by simp <;> omega) (by simp) (by simp <;> omega) fun i hi l hl => ⟨hb, ?_⟩) fun _ => id488 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    obtain rfl : i = 0 := by simpa using hi
    exact hl
  · have hq0 {q : Nat} (hq : q < 32) : 32 * w + q < 1024 := by omega
    have hv {q : Nat} (hq : q < 32) : (th h (blk h hρ 0) (32 * w + q)).2.val % 32 = q := by rw [show (th h (blk h hρ 0) (32 * w + q)).2.val = 32 * w + q from th_val h (hq0 hq)]; omega
    have hhi (q' : Nat) (hq' : q' < 1024) : ∀ b, 4 * q' ≤ b → b < 4 * q' + 4 → hst R L b < 2 ^ 32 := fun b _ _ => (hst_le R L b).trans_lt (by decide)
    -- the bins of the four
    refine .run (n := B + 24) (fun q es T => es = [] ∧ T = sc 408 1 q (v393 k (th h (blk h hρ 0) (32 * w + q))) (part R L 1 (32 * w + q)) fun x1 =>
      sc 412 2 q (v398 k (th h (blk h hρ 0) (32 * w + q))) x1 fun x2 => sc 416 4 q (v403 k (th h (blk h hρ 0) (32 * w + q))) x2 fun x3 => sc 420 8 q (v408 k (th h (blk h hρ 0) (32 * w + q))) x3 fun x4 => sc 424 16 q (v413 k (th h (blk h hρ 0) (32 * w + q))) x4 fun x5 =>
      br (v416 k (th h (blk h hρ 0) (32 * w + q))) (.act (.st (.sp .shared) 4 (dis 32 (v418 k (th h (blk h hρ 0) (32 * w + q))) 160) [x5]) fun _ => T488' (t := th h (blk h hρ 0) (32 * w + q)) ⟨F, L, R (32 * w + q)⟩ (hst R L (4 * (32 * w + q))) (hst R L (4 * (32 * w + q) + 1)) (hst R L (4 * (32 * w + q) + 2)) (hst R L (4 * (32 * w + q) + 3)) x5)
        (T488' (t := th h (blk h hρ 0) (32 * w + q)) ⟨F, L, R (32 * w + q)⟩ (hst R L (4 * (32 * w + q))) (hst R L (4 * (32 * w + q) + 1)) (hst R L (4 * (32 * w + q) + 2)) (hst R L (4 * (32 * w + q) + 3)) x5)) (fun q hq => ?_) fun es Ts' hP => ?_
    · rw [hT _ (hq0 hq), T450_next, hv hq]
      have hq1 := hq0 hq
      generalize 32 * w + q = q' at *
      refine Lw.ldS h hρ (n := B + 23) (x := fun i => hst R L (4 * q' + i)) (adr378 h hρ hq1) (by omega) (by omega) (by omega) (fun i hi => ⟨?_, hhi _ hq1 _ (by omega) (by omega)⟩) (fun i hi l hl => ⟨⟨rd0_own h (wd_own hl), fun _ _ => id, id, by simp, fun t' ht' _ hr => ?_⟩, by simp⟩) ?_
      · have := hM.hist (4 * q' + i) (by omega)
        rwa [show 288 + 4 * (4 * q' + i) = 288 + 16 * q' + 4 * i by omega] at this
      · exact wd_disj (o := 288 + 16 * q' + 4 * i) (o' := 160 + 4 * (t' / 32)) (by omega) l hl hr.2
      · refine .stop ⟨rfl, ?_⟩ rfl
        have e1 : AluOp.apply (.add 32) [hst R L (4 * q' + 3), AluOp.apply (.add 32) [hst R L (4 * q' + 2), AluOp.apply (.add 32) [hst R L (4 * q' + 1), hst R L (4 * q')]]] = part R L 1 q' := by
          have := hsum q'; have := cum_le (R := R) hL (4 * (q' + 1))
          simp only [a_add]
          unfold part
          rw [show 4 * max (q' + 1 - 1) (32 * (q' / 32)) = 4 * q' by omega]; omega
        simp only [show List.range 4 = [0, 1, 2, 3] from rfl, List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ, Nat.add_zero, e1]
    · have go {δ q : Nat} (hq : q < 32) (hδ : 0 < δ) := part_step h hρ (R := R) (w := w) hL hq hδ
      refine Ww.scan (n := B + 23) (δ := 1) (x := fun q => part R L 1 (32 * w + q)) (by decide) (fun q hq => (hP q hq).2) (fun q hq => ?_) (fun q _ => hp32 _ _) fun T1 h1 => ?_
      · have := (lanes_v h hρ (hq0 hq)).1; rwa [show (32 * w + q) % 32 = q by omega] at this
      refine Ww.scan (n := B + 22) (δ := 2) (x := fun q => part R L 2 (32 * w + q)) (by decide) (fun q hq => by rw [h1 q hq, go hq (by omega)]) (fun q hq => ?_) (fun q _ => hp32 _ _) fun T2 h2 => ?_
      · have := (lanes_v h hρ (hq0 hq)).2.1; rwa [show (32 * w + q) % 32 = q by omega] at this
      refine Ww.scan (n := B + 21) (δ := 4) (x := fun q => part R L 4 (32 * w + q)) (by decide) (fun q hq => by rw [h2 q hq, go hq (by omega)]) (fun q hq => ?_) (fun q _ => hp32 _ _) fun T3 h3 => ?_
      · have := (lanes_v h hρ (hq0 hq)).2.2.1; rwa [show (32 * w + q) % 32 = q by omega] at this
      refine Ww.scan (n := B + 20) (δ := 8) (x := fun q => part R L 8 (32 * w + q)) (by decide) (fun q hq => by rw [h3 q hq, go hq (by omega)]) (fun q hq => ?_) (fun q _ => hp32 _ _) fun T4 h4 => ?_
      · have := (lanes_v h hρ (hq0 hq)).2.2.2.1; rwa [show (32 * w + q) % 32 = q by omega] at this
      refine Ww.scan (n := B + 19) (δ := 16) (x := fun q => part R L 16 (32 * w + q)) (by decide) (fun q hq => by rw [h4 q hq, go hq (by omega)]) (fun q hq => ?_) (fun q _ => hp32 _ _) fun T5 h5 => ?_
      · have := (lanes_v h hρ (hq0 hq)).2.2.2.2.1; rwa [show (32 * w + q) % 32 = q by omega] at this
      refine Ww.lanes (P := fun q es T => es = log3 (blk h hρ 0) L R q ∧ T = tree3 (t := th h (blk h hρ 0) q) F L R q) (n := B + 18) (fun q hq => ?_) fun q es T hT => by rw [hT.2]; exact rfl
      rw [h5 q hq, go hq (by omega), (hP q hq).1]
      have hq1 := hq0 hq
      generalize 32 * w + q = q' at *
      refine Lw.br' (fun hb => ?_) fun hb => ?_
      · rw [(lanes_v h hρ hq1).2.2.2.2.2, ind_eq, not_not] at hb
        refine Lw.stS h hρ (n := B + 17) (adr418 h hρ hq1) (by simp <;> omega) (by simp) (by simp <;> omega) (.stop ⟨?_, rfl⟩ rfl)
        unfold log3
        rw [ite_eq_left hb]
        simp [Nat.mod_eq_of_lt (hp32 q' 32)]; exact hp32 q' 32
      · rw [(lanes_v h hρ hq1).2.2.2.2.2, ind_ne] at hb
        exact .stop ⟨by unfold log3; rw [ite_eq_right hb], rfl⟩ rfl
  · rintro q hq es T ⟨rfl, _⟩ y hy
    unfold log3 at hy
    split at hy
    · rw [List.mem_singleton.1 hy]; exact ⟨wd_nodup, fun l hl => wd_own hl⟩
    · cases hy
  · have ag {q q' : Nat} (hq : q < 1024) (hq' : q' < 1024) {x y} (hx : x ∈ es q) (hy : y ∈ es q') : Agree x y := by
      rw [(hP q hq).1, log3] at hx; rw [(hP q' hq').1, log3] at hy
      split at hx
      · split at hy
        · obtain rfl := List.mem_singleton.1 hx; obtain rfl := List.mem_singleton.1 hy
          by_cases he : q = q'
          · subst he; exact .inr ⟨rfl, rfl⟩
          · exact .inl (wd_disj (by omega))
        · cases hy
      · cases hx
    exact ⟨fun q hq q' hq' _ x hx y hy => ag hq hq' hx hy, fun q hq => List.pairwise_of_forall_mem_list fun x hx y hy => ag hq hq hx hy⟩
  · right
    have nw {o : Nat} (ho : o + 4 ≤ 160 ∨ 288 ≤ o) : ∀ l ∈ wd (blk h hρ 0) o, M' l = M l := fun l hl => hs l fun ⟨q, hq, x, hx, hl'⟩ => by
      rw [(hP q hq).1, log3] at hx
      split at hx
      · rw [List.mem_singleton.1 hx] at hl'
        exact wd_disj (o := o) (o' := 160 + 4 * (q / 32)) (by omega) l hl hl'
      · cases hx
    refine ⟨⟨433, fun q hq => ?_⟩, fun Ts'' hT'' => next M' Ts'' ⟨⟨hM', fun b hb => (hM.hist b hb).same (nw (by omega)), hM.above.same (nw (by omega)), hM.equal.same (nw (by omega))⟩, fun w hw => ?_⟩ fun q hq => ?_⟩
    · rw [(hP q hq).2]; unfold tree3 T488' T488; exact ⟨_, rfl⟩
    · have hx : .put (wd (blk h hρ 0) (160 + 4 * w)) (cum R L (128 * w + 128) - cum R L (128 * w)) ∈ es (32 * w + 31) := by
        rw [(hP _ (by omega)).1, log3, ite_eq_left (by omega), List.mem_singleton]
        unfold part
        rw [show (32 * w + 31) / 32 = w by omega, show 4 * (32 * w + 31 + 1) = 128 * w + 128 by omega, show 4 * max (32 * w + 31 + 1 - 32) (32 * w) = 128 * w by omega]
      exact fun j hj => hput _ (by omega) _ _ hx j _ (by simp [wd, hj])
    · rw [hT'' q hq, (hP q hq).2]
end
end Lachesis.TopK
