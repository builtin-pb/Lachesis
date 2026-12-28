import Kernels.TopK.P1

/-! # PROBE1's cluster sum, prefix sums and sub-bin at the margin -/

namespace Lachesis.TopK
open Front
noncomputable section
variable {k : KLaunch} {d : KDecoded}

section
variable {t : Thread k}
/-- What follows the cluster's sum of PROBE1's table, from its second barrier on. -/
def T11446 (F L s n b0 rm g bz : Nat) : Tree := (((((((((((((((((T11372 (t := t) F L s n b0 rm g bz).next []).next []).next []).next [0]).next [0]).next [0]).next [0]).next [0]).next [0]).next []).next [0]).next [0]).next [0]).next [0]).next [0]).next [0]).next []
/-- PROBE1's second round of the cluster's sum. -/
def prU (F L s n b0 rm g bz : Nat) : Tree := told (v9491 k t) (v1613 k t) fun a => sm1 4490 (dis 32 a 0) (t.2.val % 32) (T11446 (t := t) F L s n b0 rm g bz)
set_option maxRecDepth 100000 in
theorem T11372_next (F L s n b0 rm g bz : Nat) : (((T11372 (t := t) F L s n b0 rm g bz).next []).next []).next [] = told (v9458 k t) (v1613 k t) fun a => sm1 4453 (dis 32 a 0) (t.2.val % 32) (prU (t := t) F L s n b0 rm g bz) := by
  unfold prU T11446 T11372; rfl
set_option maxRecDepth 100000 in
theorem T11446_arr {F L s n b0 rm g bz : Nat} : ∃ K K', T11446 (t := t) F L s n b0 rm g bz = .act (.arr 4497) K ∧ K [] = .act (.await 4498) K' := ⟨_, _, rfl, rfl⟩
set_option maxRecDepth 100000 in
theorem T11446_next (F L s n b0 rm g bz : Nat) : ((T11446 (t := t) F L s n b0 rm g bz).next []).next [] = pfT 4503 4506 4509 4512 4515 (t.2.val % 32) (v393 k t) (v398 k t) (v403 k t) (v408 k t) (v413 k t) (v416 k t) (dis 32 (v9521 k t) 148096) (dis 32 (v418 k t) 400)
    fun a0 a1 x => T11479 (t := t) F L s n b0 rm a0 a1 x g bz := by
  unfold T11446 T11372; rfl
set_option maxRecDepth 100000 in
theorem T11479_next (F L s n b0 rm g bz a0 a1 x : Nat) : (T11479 (t := t) F L s n b0 rm a0 a1 x g bz).next [] = w0T 4529 4532 4535 4538 4541 (t.2.val % 32) (v393 k t) (v398 k t) (v403 k t) (v408 k t) (v413 k t) (v3548 k t) (dis 32 (v421 k t) 400)
    (T11507 (t := t) F L s n b0 rm a0 a1 x g bz) := by
  unfold T11479; rfl
set_option maxRecDepth 100000 in
theorem T11507_next (F L s n b0 rm g bz a0 a1 x : Nat) : (T11507 (t := t) F L s n b0 rm a0 a1 x g bz).next [] = mgT (win k t) (v3578 k t) (dis 32 (v418 k t) 396) rm a0 a1 x (v3587 k t) (v1342 k t) (T11529 (t := t) F L s n b0 rm g bz) := by
  unfold T11507 T11513; rfl
set_option maxRecDepth 100000 in
theorem T11529_next (F L s n b0 rm g bz : Nat) : (T11529 (t := t) F L s n b0 rm g bz).next [] = br (v52 k t) (.act (.ld (.sp .shared) 4 2 (win k t + 1664)) fun a => .act (.st (.sp .shared) 4 (win k t + 1664) [AluOp.apply (.shl 32) [a.getD 0 0, 11], AluOp.apply (.sub 32) [rm, a.getD 1 0], 1, 0]) fun _ => T11536 (t := t) F L s n b0 g rm bz) (T11536 (t := t) F L s n b0 g rm bz) := by
  unfold T11529; rfl
theorem T11536_next (F L s n b0 g rm bz : Nat) : (T11536 (t := t) F L s n b0 g rm bz).next [] = .act (.ld (.sp .shared) 4 2 (win k t + 1664)) fun a => T11538 (t := t) F L s n b0 g (a.getD 1 0) rm bz 0 1 (a.getD 0 0) := by
  unfold T11536; rfl
end

section
variable (h : Setup k d) {ρ : Nat} (hρ : ρ < rows k) {r q : Nat}
include h hρ

/-- Where a place of one's own lies in block `R`. -/
theorem mapa_own {R o' : Nat} (hr : r < 8) (hR : R < 8) (ho : o' ≤ 156416) : (eb h hρ r q).mapa (win k (tb h hρ r q) + (1280 + o')) R = some (R * 2 ^ 24 + (1280 + o')) := by
  rw [h.mapa, win_r h hρ hr]
  have g1 : (r * 2 ^ 24 + (1280 + o')) / W24 = r := by change _ / 2 ^ 24 = _; omega
  have g2 : (r * 2 ^ 24 + (1280 + o')) % W24 = 1280 + o' := by change _ % 2 ^ 24 = _; omega
  rw [g1, g2, ite_eq_left ⟨hr, by omega⟩]

/-- PROBE1's two words, as `sum2` has them. -/
theorem prb_sum {F L s n b0 rm g bz : Nat} (hr : r < 8) (hq : q < 1024) : Mp (eb h hρ r q) ((((T11372 (t := tb h hρ r q) F L s n b0 rm g bz).next []).next []).next []) (sm1 4453 (q % 8 * 2 ^ 24 + (1280 + (148096 + 4 * (256 * r + q / 8)))) (q % 32) (prU (t := tb h hρ r q) F L s n b0 rm g bz)) ∧
    Mp (eb h hρ r q) (prU (t := tb h hρ r q) F L s n b0 rm g bz) (sm1 4490 (q % 8 * 2 ^ 24 + (1280 + (148096 + 4 * (256 * r + 128 + q / 8)))) (q % 32) (T11446 (t := tb h hρ r q) F L s n b0 rm g bz)) := by
  have hw := win_r h hρ (q := q) hr
  have h2 : v2 k (tb h hρ r q) = q := th_val h hq
  have hl : (tb h hρ r q).2.val % 32 = q % 32 := by rw [show (tb h hρ r q).2.val = q from h2]
  obtain ⟨x1, x2⟩ := half_ix hr hq
  have e7 : v1613 k (tb h hρ r q) = q % 8 := by rw [v1613, h2, a_and, show 7 = 2 ^ 3 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; omega
  have hv0 : v0 k (tb h hρ r q) = r := blk_rk h hρ hr
  have g0 : v1610 k (tb h hρ r q) = win k (tb h hρ r q) + 1280 + 1099511627776 := win_gen (by omega)
  have a1 : v9458 k (tb h hρ r q) = win k (tb h hρ r q) + (1280 + (148096 + 4 * (256 * r + q / 8))) := by
    have : v9458 k (tb h hρ r q) = rA (AluOp.apply (.add 64) [v1610 k (tb h hρ r q), (AluOp.mulWide 32 false).apply [AluOp.apply (.or 32) [AluOp.apply (.shl 32) [v0 k (tb h hρ r q), 7], AluOp.apply (.shr 32 false) [v2 k (tb h hρ r q), 3]], 4]]) (AluOp.apply (.shl 32) [v0 k (tb h hρ r q), 7]) 148096 := rfl
    rw [this, hv0, h2]; exact rA_half g0 (by omega) hr hq (by omega)
  have a2 : v9491 k (tb h hρ r q) = win k (tb h hρ r q) + (1280 + (148096 + 4 * (256 * r + 128 + q / 8))) := by
    have : v9491 k (tb h hρ r q) = rA (v1610 k (tb h hρ r q)) (AluOp.apply (.or 32) [AluOp.apply (.shl 32) [v0 k (tb h hρ r q), 8], AluOp.apply (.shr 32 false) [AluOp.apply (.or 32) [v2 k (tb h hρ r q), 1024], 3]]) 148096 := rfl
    rw [this, hv0, h2, x2]; exact rA_eq g0 (by omega) (by omega) (by omega)
  constructor
  · refine .inr ⟨_, _, _, q % 8 * 2 ^ 24 + (1280 + (148096 + 4 * (256 * r + q / 8))), T11372_next F L s n b0 rm g bz, ?_, by omega, ?_⟩
    · rw [a1, e7]; exact mapa_own h hρ hr (by omega) (by omega)
    · beta_reduce; rw [dis0 (by omega), hl]
  · refine .inr ⟨_, _, _, q % 8 * 2 ^ 24 + (1280 + (148096 + 4 * (256 * r + 128 + q / 8))), rfl, ?_, by omega, ?_⟩
    · rw [a2, e7]; exact mapa_own h hρ hr (by omega) (by omega)
    · beta_reduce; rw [dis0 (by omega), hl]

theorem prb_regs (hr : r < 8) (hq : q < 1024) : v47 k (tb h hρ r q) = q % 32 ∧ v48 k (tb h hρ r q) = q / 32 ∧ dis 32 (v9521 k (tb h hρ r q)) 148096 = win k (tb h hρ r q) + (1280 + (148096 + 4 * (2 * q))) ∧ dis 32 (v418 k (tb h hρ r q)) 400 = win k (tb h hρ r q) + (1280 + (400 + 4 * (q / 32))) ∧
    dis 32 (v421 k (tb h hρ r q)) 400 = win k (tb h hρ r q) + (1280 + (400 + 4 * (q % 32))) ∧ dis 32 (v418 k (tb h hρ r q)) 396 = win k (tb h hρ r q) + (1280 + (396 + 4 * (q / 32))) ∧ v3587 k (tb h hρ r q) = 2 * q + 1 ∧ v1342 k (tb h hρ r q) = 2 * q := by
  have hw := win_r h hρ (q := q) hr
  have h2 : v2 k (tb h hρ r q) = q := th_val h hq
  have e1 : v47 k (tb h hρ r q) = q % 32 := by rw [v47, h2, a_and, show 31 = 2 ^ 5 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; omega
  have e2 : v48 k (tb h hρ r q) = q / 32 := by rw [v48, h2, a_shr, show Nat.min (5 % 2 ^ 32) 32 = 5 from rfl, Nat.shiftRight_eq_div_pow]; omega
  have e3 : v1342 k (tb h hρ r q) = 2 * q := by rw [v1342, h2, a_shl, show Nat.min (1 % 2 ^ 32) 32 = 1 from rfl]; omega
  have e4 : v418 k (tb h hρ r q) = win k (tb h hρ r q) + 1280 + 4 * (q / 32) := by rw [v418, v50, v417, e2, a_shl, show Nat.min (2 % 2 ^ 32) 32 = 2 from rfl, a_add]; omega
  refine ⟨e1, e2, ?_, ?_, ?_, ?_, ?_, e3⟩
  · have e5 : v9521 k (tb h hρ r q) = win k (tb h hρ r q) + 1280 + 8 * q := by rw [v9521, v1291, v1274, v1090, v50, v54, h2, a_shl, a_shl, show Nat.min (3 % 2 ^ 32) 32 = 3 from rfl, show Nat.min (2 % 2 ^ 32) 32 = 2 from rfl, a_add (x := win k _ + 1280), show ∀ x y, AluOp.apply (.sub 32) [x, y] = sb x y from fun _ _ => rfl, sb_eq (by omega) (by omega), a_add]; omega
    rw [e5]; exact (disp (j := 148096) (by omega)).trans (by omega)
  · rw [e4]; exact (disp (j := 400) (by omega)).trans (by omega)
  · rw [v421, v50, v419, e1, a_shl, show Nat.min (2 % 2 ^ 32) 32 = 2 from rfl, a_add, Nat.mod_eq_of_lt (by omega)]; exact (disp (j := 400) (by omega)).trans (by omega)
  · rw [e4]; exact (disp (j := 396) (by omega)).trans (by omega)
  · rw [v3587, e3, a_add]; omega

omit h hρ in
theorem lnc_of {f1 f2 f3 f4 f5 l : Nat → Nat} (hl : ∀ q < 1024, l q = q % 32) (h1 : ∀ q, f1 q = AluOp.apply (.setp .eq 32 false) [l q, 0]) (h2 : ∀ q, f2 q = AluOp.apply (.setp .lt 32 false) [l q, 2]) (h3 : ∀ q, f3 q = AluOp.apply (.setp .lt 32 false) [l q, 4]) (h4 : ∀ q, f4 q = AluOp.apply (.setp .lt 32 false) [l q, 8]) (h5 : ∀ q, f5 q = AluOp.apply (.setp .lt 32 false) [l q, 16]) : LnC f1 f2 f3 f4 f5 := fun q hq => by
  rw [h1, h2, h3, h4, h5, hl q hq]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [a_eq]; exact ind_iff (by omega)
  all_goals (rw [a_ltu]; exact ind_iff (by omega))

/-- What PROBE1 hands on: the place of the sub-bin's first key, how many are still wanted, that it was taken. -/
structure Pk2 (c : Nat) (H : Nat → Nat) (x rm : Nat) (M : Mem) : Prop where
  w0 : Holds4 M c 384 (2048 * x)
  w1 : Holds4 M c 388 (rm - (cuH H 2048 - cuH H (x + 1)))
  w2 : Holds4 M c 392 1
  w3 : Holds4 M c 396 0

set_option maxRecDepth 100000 in
/-- **PROBE1 after the cluster's sum**: four phases, to its return. -/
theorem prb2 {F L s n b0 rm g bz x m B b : Nat} {rd O D : Loc → Prop} {Fin : Mem → (Nat → Tree) → Prop} {H : Nat → Nat} {M : Mem} {Ts : Nat → Tree} (hr : r < 8) (Fr : Fr2 (blk h hρ r) 148096 rd O) (hpl : ∀ l, O l → (M l).plain) (hs : cuH H 2048 ≤ 2 ^ 20) (hrm : rm ≤ 2 ^ 20) (hx : x < 2048) (hb : IsBin (cuH H) rm x)
    (hH : ∀ t < 2048, Holds4 M (blk h hρ r) (148096 + 4 * t) (H t)) (hT : ∀ q < 1024, Ts q = ((T11446 (t := tb h hρ r q) F L s n b0 rm g bz).next []).next [])
    (next : ∀ M' Ts, (∀ l, O l → (M' l).plain) → Off2 (blk h hρ r) M M' → Pk2 (blk h hρ r) H x rm M' → (∀ q < 1024, Ts q = (T11536 (t := tb h hρ r q) F L s n b0 g rm bz).next []) → Cta (eb h hρ r) (mem0 k d) (Given k) rd O D false (B + 9) Fin m (b + 4) M' Ts) :
    Cta (eb h hρ r) (mem0 k d) (Given k) rd O D false (B + 9) Fin (m + 4) b M Ts := by
  have hl (q : Nat) (hq : q < 1024) : (tb h hρ r q).2.val % 32 = q % 32 := by rw [show (tb h hρ r q).2.val = q from th_val h hq]
  have rg (q : Nat) (hq : q < 1024) := prb_regs h hρ hr hq
  refine pre2k h hρ (b := b) (n := m + 3) (B := B) (site := 4520) (o := 148096) (H := H) (v1 := fun q => v393 k (tb h hρ r q)) (v2 := fun q => v398 k (tb h hρ r q)) (v3 := fun q => v403 k (tb h hρ r q)) (v4 := fun q => v408 k (tb h hρ r q)) (v5 := fun q => v413 k (tb h hρ r q)) (v6 := fun q => v416 k (tb h hρ r q))
    (ad := fun q => dis 32 (v9521 k (tb h hρ r q)) 148096) (ad' := fun q => dis 32 (v418 k (tb h hρ r q)) 400) (Nx := fun q a0 a1 x => T11479 (t := tb h hρ r q) F L s n b0 rm a0 a1 x g bz) hr Fr hpl hs hH
    (lnc_of (l := fun q => v47 k (tb h hρ r q)) (fun q hq => (rg q hq).1) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)) (fun q hq => ?_) (fun q hq => (rg q hq).2.2.1) (fun q hq => (rg q hq).2.2.2.1) (fun q hq => by rw [hT q hq, T11446_next, hl q hq]) (fun q _ a0 a1 x => ⟨_, rfl⟩) fun M1 T1 hp1 hf1 hw1 hT1 => ?_
  · beta_reduce; rw [v416, (rg q hq).1, a_ne]; exact ind_iff (by omega)
  refine pre2k0 h hρ (b := b + 1) (n := m + 2) (B := B) (site := 4546) (o := 148096) (H := H) (v1 := fun q => v393 k (tb h hρ r q)) (v2 := fun q => v398 k (tb h hρ r q)) (v3 := fun q => v403 k (tb h hρ r q)) (v4 := fun q => v408 k (tb h hρ r q)) (v5 := fun q => v413 k (tb h hρ r q)) (v6 := fun q => v3548 k (tb h hρ r q))
    (ad := fun q => dis 32 (v421 k (tb h hρ r q)) 400) (Nx := fun q => T11507 (t := tb h hρ r q) F L s n b0 rm (H (2 * q)) (H (2 * q + 1)) (cuH H (2 * q + 2) - cuH H (64 * (q / 32))) g bz) hr Fr hp1 hs hw1
    (lnc_of (l := fun q => v47 k (tb h hρ r q)) (fun q hq => (rg q hq).1) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)) (fun q hq => ?_) (fun q hq => (rg q hq).2.2.2.2.1) (fun q hq => by rw [hT1 q hq, T11479_next, hl q hq]) (fun q _ => ⟨_, rfl⟩) fun M2 T2 hp2 hf2 hw2 hT2 => ?_
  · beta_reduce; rw [v3548, (rg q hq).2.1, a_ne]; exact ind_iff (by omega)
  refine mgn2k h hρ (b := b + 1 + 1) (n := m + 1) (B := B + 5) (site := 4568) (o := 148096) (H := H) (x := x) (rm := rm) (v6 := fun q => v3578 k (tb h hρ r q)) (ad := fun q => dis 32 (v418 k (tb h hρ r q)) 396) (i1 := fun q => v3587 k (tb h hρ r q)) (i0 := fun q => v1342 k (tb h hρ r q))
    (Nx := fun q => T11529 (t := tb h hρ r q) F L s n b0 rm g bz) hr Fr hp2 hs hrm hx hb hw2 (fun q hq => ?_) (fun q hq _ => (rg q hq).2.2.2.2.2.1) (fun q hq => (rg q hq).2.2.2.2.2.2) (fun q hq => by rw [hT2 q hq, T11507_next]) (fun q _ => ⟨_, rfl⟩) fun M3 T3 hp3 hf3 hw3 hT3 => ?_
  · beta_reduce; rw [v3578, (rg q hq).2.1, a_eq]; exact ind_iff (by omega)
  -- thread 0 turns the finder's words into the probe's
  have hf13 := (hf1.trans hf2).trans hf3
  have hcx : cuH H (x + 1) ≤ cuH H 2048 := cuH_mono H (by omega)
  let vF (i : Nat) : Nat := if i = 0 then 2048 * x else if i = 1 then rm - (cuH H 2048 - cuH H (x + 1)) else if i = 2 then 1 else 0
  let lg (q : Nat) : List Eff := if q = 0 then (List.range 4).map fun i => .put (wd (blk h hρ r) (384 + 4 * i)) (vF i) else []
  let Te (q : Nat) : Tree := T11536 (t := tb h hρ r q) F L s n b0 g rm bz
  have mem {q : Nat} {e : Eff} (he : e ∈ lg q) : q = 0 ∧ ∃ i < 4, e = .put (wd (blk h hρ r) (384 + 4 * i)) (vF i) := by
    simp only [lg] at he; split at he
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 he; exact ⟨‹_›, i, List.mem_range.1 hi, rfl⟩
    · cases he
  have h97 {q : Nat} (hq : q < 1024) : v52 k (tb h hρ r q) = ind (¬q = 0) := by rw [v52, show v2 k (tb h hρ r q) = q from th_val h hq, a_ne]; exact ind_iff (by omega)
  refine Cta.phase (B := B + 9) (n := m) (b := b + 1 + 1 + 1) (R := fun q l => q = 0 ∧ ∃ i < 4, l ∈ wd (blk h hρ r) (384 + 4 * i)) (A := fun _ => False) (fun q es T => es = lg q ∧ T = Te q) hp3 (fun _ _ h => by cases h) (fun _ h => h.elim) (fun q hq => ?_) (fun w hw => ?_) (fun q hq es T hP => ?_) (fun es fin Ts' hP _ => ?_) fun es fin Ts' M' hP hf hpl' hs' hO hput htick => ?_
  · rw [hT3 q hq, T11529_next, h97 hq]
    refine Free.br' (fun hc => ?_) fun _ => .inl rfl
    have hc := not_not.1 (ind_eq.1 hc)
    exact .inr (.inl ⟨trivial, fun a _ => .inr (.inl ⟨st_intoR h hρ (o := 384) (by omega) (by simp) (by simp) (by simp) fun i hi l hl => ⟨hc, i, hi, hl⟩, fun _ _ => .inl rfl⟩)⟩)
  · refine Ww.lanes (P := fun q es T => es = lg q ∧ T = Te q) (n := B + 8) (fun q hq => ?_) fun q es T hT => by rw [hT.2]; exact rfl
    have hq1 : 32 * w + q < 1024 := by omega
    generalize 32 * w + q = q' at *
    beta_reduce
    rw [hT3 _ hq1, T11529_next, h97 hq1]
    refine Lw.br' (fun hc => ?_) fun hc => ?_
    swap
    · exact .stop ⟨by simp only [lg]; rw [ite_eq_right (ind_ne.1 hc)], rfl⟩ rfl
    have hc := not_not.1 (ind_eq.1 hc)
    have hIs := hb
    unfold IsBin at hIs
    refine Lw.ldR h hρ (n := B + 7) (o := 384) (m := 2) (x := fun i => if i = 0 then x else cuH H 2048 - cuH H (x + 1)) (by omega) (by omega) (by omega) (by omega) (fun i hi => ?_) (fun i hi l hl => ⟨⟨(Fr.wd (i := 384 + 4 * i) (by omega) (by omega) l hl).2, (fun h => by cases h), id, by simp, fun t' _ hne hr' => hne (hr'.1.trans hc.symm)⟩, by simp⟩) ?_
    · obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
      · exact ⟨hw3.w0, by simp; omega⟩
      · exact ⟨hw3.w1, by simp; omega⟩
    refine Lw.stR h hρ (n := B + 6) (o := 384) (by omega) (by simp) (by simp) (by simp) (.stop ⟨?_, rfl⟩ rfl)
    have e1 : AluOp.apply (.shl 32) [x, 11] = 2048 * x := by rw [a_shl, show Nat.min (11 % 2 ^ 32) 32 = 11 from rfl]; omega
    have e2 : AluOp.apply (.sub 32) [rm, cuH H 2048 - cuH H (x + 1)] = rm - (cuH H 2048 - cuH H (x + 1)) := sb_eq (by omega) (by omega)
    simp only [show List.range 2 = [0, 1] from rfl, List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ, ite_true, one_ne_zero, ite_false, e1, e2]
    simp only [lg]; rw [ite_eq_left hc]
    simp only [show ([2048 * x, rm - (cuH H 2048 - cuH H (x + 1)), 1, 0] : List Nat).length = 4 from rfl, show List.range 4 = [0, 1, 2, 3] from rfl, List.map_cons, List.map_nil, List.nil_append]
    simp [vF]; omega
  · rw [hP.1]; intro e he
    obtain ⟨_, i, hi, rfl⟩ := mem he; exact ⟨wd_nodup, fun l hl => (Fr.wd (by omega) (by omega) l hl).1⟩
  · have ag {q q' : Nat} (hq : q < 1024) (hq' : q' < 1024) {x y} (hx : x ∈ es q) (hy : y ∈ es q') : Agree x y := by
      rw [(hP q hq).1] at hx; rw [(hP q' hq').1] at hy
      obtain ⟨_, i, hi, rfl⟩ := mem hx; obtain ⟨_, i', hi', rfl⟩ := mem hy
      by_cases he : i = i'
      · subst he; exact .inr ⟨rfl, rfl⟩
      · exact .inl (wd_disj (by omega))
    exact ⟨fun q hq q' hq' _ x hx y hy => ag hq hq' hx hy, fun q hq => List.pairwise_of_forall_mem_list fun x hx y hy => ag hq hq hx hy⟩
  have get (i : Nat) (hi : i < 4) : Holds4 M' (blk h hρ r) (384 + 4 * i) (vF i) := fun j hj => hput 0 (by omega) (wd (blk h hρ r) (384 + 4 * i)) (vF i) (by rw [(hP _ (by omega)).1]; simp only [lg, ite_true]; exact List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩) j (sr (blk h hρ r) (384 + 4 * i + j)) (by simp [wd, hj])
  have hoff : Off2 (blk h hρ r) M M' := hf13.trans fun l hl => hs' l fun ⟨q, hq, x, hx, hl'⟩ => by
    rw [(hP q hq).1] at hx
    obtain ⟨_, i, hi, rfl⟩ := mem hx
    obtain ⟨j, hj, e⟩ := wd_mem.1 hl'; exact hl _ (by omega) (by omega) e
  have hPk : Pk2 (blk h hρ r) H x rm M' := ⟨get 0 (by omega), get 1 (by omega), get 2 (by omega), get 3 (by omega)⟩
  refine .inr ⟨⟨4574, fun q hq => by rw [(hP q hq).2]; exact ⟨_, rfl⟩⟩, fun T5 hT5 => ?_⟩
  exact next M' T5 hpl' hoff hPk fun q hq => by rw [hT5 q hq, (hP q hq).2]
end
end
end Lachesis.TopK
#print axioms Lachesis.TopK.prb2
