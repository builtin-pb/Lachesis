import Kernels.TopK.M3

/-! # The bin of the last score chosen -/

namespace Lachesis.TopK
open Front
variable {k : KLaunch} {d : KDecoded}

/-- `b` is the bin where the 2,048th score lies. -/
def IsThr (R : Nat → Nat → Nat) (L b : Nat) : Prop := L - cum R L (b + 1) ≤ 2047 ∧ 2048 ≤ L - cum R L b
theorem thr_unique {R : Nat → Nat → Nat} {L b b' : Nat} (h : IsThr R L b) (h' : IsThr R L b') : b = b' := by
  rcases Nat.lt_trichotomy b b' with hb | hb | hb
  · have := cum_mono (R := R) (L := L) (show b + 1 ≤ b' from hb); have := h.1; have := h'.2; omega
  · exact hb
  · have := cum_mono (R := R) (L := L) (show b' + 1 ≤ b from hb); have := h'.1; have := h.2; omega
theorem thr_exists {R : Nat → Nat → Nat} {L : Nat} (h1 : 2048 < L) (h2 : L ≤ 16384) : ∃ b < 4096, IsThr R L b := by
  by_contra hn
  push Not at hn
  have : ∀ b ≤ 4096, 2048 ≤ L - cum R L b := by
    intro b
    induction b with
    | zero => intro _; rw [cum_zero]; omega
    | succ b ih =>
      intro hb
      have h3 := ih (by omega)
      by_contra h4
      exact hn b (by omega) ⟨by omega, h3⟩
  have := this 4096 le_rfl
  rw [cum_all h2 le_rfl] at this; omega

noncomputable instance {R : Nat → Nat → Nat} {L b : Nat} : Decidable (IsThr R L b) := by unfold IsThr; infer_instance

/-- The word of four that the finder writes. -/
noncomputable def puts4 (c L : Nat) (R : Nat → Nat → Nat) (b : Nat) : List Eff := if IsThr R L b then [.put (wd c 144) b, .put (wd c 148) (L - cum R L (b + 1)), .put (wd c 152) (hst R L b), .put (wd c 156) 0] else []

/-- A finder's store, where its condition holds. -/
def fnd (c a : Nat) (vs : List Nat) (X : Tree) : Tree := br c (.act (.st (.sp .shared) 4 a vs) fun _ => X) X

noncomputable def T534' {t : Thread k} (p : Kp) : Tree :=
  T534 (t := t) p.F p.L p.L (p.R 3) (p.R 2) (p.R 5) (p.R 4) (p.R 7) (p.R 6) (AluOp.apply (.shl 32) [p.R 0, 16]) (AluOp.apply (.and 32) [p.R 0, 4294901760]) (key (p.R 0)) (AluOp.apply (.shr 32 false) [key (p.R 0), 20]) (AluOp.apply (.shl 32) [p.R 1, 16]) (AluOp.apply (.and 32) [p.R 1, 4294901760])
    (AluOp.apply (.and 32) [AluOp.apply (.shr 32 false) [key (p.R 1), 4], 4095]) (AluOp.apply (.shr 32 false) [key (p.R 1), 20])

abbrev cnd (L x y : Nat) : Nat := AluOp.apply (.or 1) [AluOp.apply (.setp .gt 32 false) [AluOp.apply (.sub 32) [L, x], 2047], AluOp.apply (.setp .lt 32 false) [y, 2048]]
abbrev ad (x y : Nat) : Nat := AluOp.apply (.add 32) [x, y]
abbrev sb (x y : Nat) : Nat := AluOp.apply (.sub 32) [x, y]

set_option maxRecDepth 100000 in
theorem T488_next {t : Thread k} (p : Kp) (d0 d1 d2 d3 s : Nat) : (T488' (t := t) p d0 d1 d2 d3 s).next [] =
    .act (.ld (.sp .shared) 4 1 (dis 32 (v421 k t) 160)) fun a => .act (.coll 440 (AluOp.apply .selp [a.getD 0 0, 0, v423 k t] % 2 ^ 32) (reduxF (.add 32) 0)) fun a =>
      let y := ad (sb s (ad d3 (ad d2 (ad d1 d0)))) (a.getD 0 0)
      fnd (cnd p.L (ad d0 y) (sb p.L y)) (win k t + 1424) [v54 k t, sb p.L (ad d0 y), bits (AluOp.apply (.pack 32) [d0, d1]) (0 * 32) 32, 0] <|
      fnd (cnd p.L (ad (ad d1 d0) y) (ad d1 (sb p.L (ad (ad d1 d0) y)))) (win k t + 1424) [v178 k t, sb p.L (ad (ad d1 d0) y), bits (AluOp.apply (.pack 32) [d0, d1]) (1 * 32) 32, 0] <|
      fnd (cnd p.L (ad (ad d2 (ad d1 d0)) y) (ad d2 (sb p.L (ad (ad d2 (ad d1 d0)) y)))) (win k t + 1424) [v184 k t, sb p.L (ad (ad d2 (ad d1 d0)) y), bits (AluOp.apply (.pack 32) [d2, d3]) (0 * 32) 32, 0] <|
      fnd (cnd p.L (ad (ad d3 (ad d2 (ad d1 d0))) y) (ad d3 (sb p.L (ad (ad d3 (ad d2 (ad d1 d0))) y)))) (win k t + 1424) [v190 k t, sb p.L (ad (ad d3 (ad d2 (ad d1 d0))) y), bits (AluOp.apply (.pack 32) [d2, d3]) (1 * 32) 32, 0] (T534' (t := t) p) := by
  unfold T488' T488; rfl

theorem sb_eq {x y : Nat} (h : y ≤ x) (hx : x < 2 ^ 32) : sb x y = x - y := by
  unfold sb; rw [a_sub, show ((x : Int) - y) = ((x - y : Nat) : Int) by omega]; exact ofInt_nat (by omega)
theorem ad_eq {x y : Nat} (h : x + y < 2 ^ 32) : ad x y = x + y := by unfold ad; rw [a_add, Nat.mod_eq_of_lt h]
theorem pack_lo {x y : Nat} (hx : x < 2 ^ 32) (hy : y < 2 ^ 32) : bits (AluOp.apply (.pack 32) [x, y]) (0 * 32) 32 = x ∧ bits (AluOp.apply (.pack 32) [x, y]) (1 * 32) 32 = y := by
  change bits (cat 32 y x) _ _ = _ ∧ bits (cat 32 y x) _ _ = _
  unfold bits cat; constructor <;> omega
theorem cnd_eq {R : Nat → Nat → Nat} {L b x z : Nat} (hL : L ≤ 16384) (hx : x = cum R L (b + 1)) (hz : z = L - cum R L b) : cnd L x z = ind (¬IsThr R L b) := by
  have h1 := cum_le (R := R) hL (b + 1)
  have h2 : AluOp.apply (.setp .gt 32 false) [AluOp.apply (.sub 32) [L, x], 2047] = ind (2047 < L - x) := by
    rw [show AluOp.apply (.sub 32) [L, x] = L - x from sb_eq (by omega) (by omega), a_gtu, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have h3 : AluOp.apply (.setp .lt 32 false) [z, 2048] = ind (z < 2048) := by rw [a_ltu, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  unfold cnd
  rw [h2, h3, c_or1]
  unfold ind IsThr
  subst hx hz
  split <;> split <;> first | rfl | omega

theorem sum_warps (D : Nat → Nat) (hm : ∀ i, D i ≤ D (i + 1)) (h0 : D 0 = 0) (w : Nat) : ∀ n, ((List.range n).map fun i => if i < w then D (i + 1) - D i else 0).sum = D (min n w)
  | 0 => by simp [h0]
  | n + 1 => by
    rw [List.range_succ, List.map_append, List.sum_append, sum_warps D hm h0 w n]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
    by_cases h : n < w
    · rw [ite_eq_left h, show min n w = n by omega, show min (n + 1) w = n + 1 by omega]; have := hm n; omega
    · rw [ite_eq_right h, show min n w = w by omega, show min (n + 1) w = w by omega]; rfl

section
variable (h : Setup k d) {ρ : Nat} (hρ : ρ < rows k)
include h hρ

/-- The finder's memory. -/
structure Found (k : KLaunch) (d : KDecoded) (ρ c L : Nat) (R : Nat → Nat → Nat) (b : Nat) (M : Mem) : Prop extends Mid k d ρ c M where
  thr : b < 4096 ∧ IsThr R L b
  above : Holds4 M c 0 0
  equal : Holds4 M c 128 0
  w0 : Holds4 M c 144 b
  w1 : Holds4 M c 148 (L - cum R L (b + 1))
  w2 : Holds4 M c 152 (hst R L b)
  w3 : Holds4 M c 156 0

theorem adr421 {q : Nat} (hq : q < 1024) : dis 32 (v421 k (th h (blk h hρ 0) q)) 160 = 1280 + (160 + 4 * (q % 32)) := by
  simp only [v421, v50, v419, lane47 h hρ hq, win0 h _ (rk0 h hρ), a_shl, a_add, show Nat.min (2 % 2 ^ 32) 32 = 2 from rfl]
  rw [show (0 + 1280 + q % 32 * 2 ^ 2 % 2 ^ 32) % 2 ^ 32 = 1280 + 4 * (q % 32) by omega]
  exact (disp (j := 160) (by omega)).trans (by omega)
theorem s385 {q : Nat} (hq : q < 1024) : v178 k (th h (blk h hρ 0) q) = 4 * q + 1 ∧ v184 k (th h (blk h hρ 0) q) = 4 * q + 2 ∧ v190 k (th h (blk h hρ 0) q) = 4 * q + 3 ∧ v54 k (th h (blk h hρ 0) q) = 4 * q := by
  have hv : (th h (blk h hρ 0) q).2.val = q := th_val h hq
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [v178, a_add, s76 h, hv]; omega
  · simp only [v184, a_add, s76 h, hv]; omega
  · simp only [v190, a_add, s76 h, hv]; omega
  · rw [s54 h, hv]

/-- The finder's four stores, as they are. -/
noncomputable def finder {t : Thread k} (F L : Nat) (R : Nat → Nat → Nat) (q : Nat) : Tree :=
  let st (b : Nat) (X : Tree) := fnd (ind (¬IsThr R L b)) 1424 [b, L - cum R L (b + 1), hst R L b, 0] X
  st (4 * q) <| st (4 * q + 1) <| st (4 * q + 2) <| st (4 * q + 3) <| T534' (t := t) ⟨F, L, R q⟩

theorem finder_eq {q F L y : Nat} {R : Nat → Nat → Nat} (hq : q < 1024) (hL : L ≤ 16384) (hy : y = cum R L (4 * q)) :
    (fnd (cnd L (ad (hst R L (4 * q)) y) (sb L y)) (win k (th h (blk h hρ 0) q) + 1424) [v54 k (th h (blk h hρ 0) q), sb L (ad (hst R L (4 * q)) y), bits (AluOp.apply (.pack 32) [hst R L (4 * q), hst R L (4 * q + 1)]) (0 * 32) 32, 0] <|
      fnd (cnd L (ad (ad (hst R L (4 * q + 1)) (hst R L (4 * q))) y) (ad (hst R L (4 * q + 1)) (sb L (ad (ad (hst R L (4 * q + 1)) (hst R L (4 * q))) y)))) (win k (th h (blk h hρ 0) q) + 1424) [v178 k (th h (blk h hρ 0) q), sb L (ad (ad (hst R L (4 * q + 1)) (hst R L (4 * q))) y), bits (AluOp.apply (.pack 32) [hst R L (4 * q), hst R L (4 * q + 1)]) (1 * 32) 32, 0] <|
      fnd (cnd L (ad (ad (hst R L (4 * q + 2)) (ad (hst R L (4 * q + 1)) (hst R L (4 * q)))) y) (ad (hst R L (4 * q + 2)) (sb L (ad (ad (hst R L (4 * q + 2)) (ad (hst R L (4 * q + 1)) (hst R L (4 * q)))) y)))) (win k (th h (blk h hρ 0) q) + 1424) [v184 k (th h (blk h hρ 0) q), sb L (ad (ad (hst R L (4 * q + 2)) (ad (hst R L (4 * q + 1)) (hst R L (4 * q)))) y), bits (AluOp.apply (.pack 32) [hst R L (4 * q + 2), hst R L (4 * q + 3)]) (0 * 32) 32, 0] <|
      fnd (cnd L (ad (ad (hst R L (4 * q + 3)) (ad (hst R L (4 * q + 2)) (ad (hst R L (4 * q + 1)) (hst R L (4 * q))))) y) (ad (hst R L (4 * q + 3)) (sb L (ad (ad (hst R L (4 * q + 3)) (ad (hst R L (4 * q + 2)) (ad (hst R L (4 * q + 1)) (hst R L (4 * q))))) y)))) (win k (th h (blk h hρ 0) q) + 1424) [v190 k (th h (blk h hρ 0) q), sb L (ad (ad (hst R L (4 * q + 3)) (ad (hst R L (4 * q + 2)) (ad (hst R L (4 * q + 1)) (hst R L (4 * q))))) y), bits (AluOp.apply (.pack 32) [hst R L (4 * q + 2), hst R L (4 * q + 3)]) (1 * 32) 32, 0] (T534' (t := th h (blk h hρ 0) q) ⟨F, L, R q⟩)) =
    finder (t := th h (blk h hρ 0) q) F L R q := by
  subst hy
  have a1 : cum R L (4 * q + 1) = _ := cum_succ _; have a2 : cum R L (4 * q + 2) = _ := cum_succ (4 * q + 1); have a3 : cum R L (4 * q + 3) = _ := cum_succ (4 * q + 2); have a4 : cum R L (4 * q + 4) = _ := cum_succ (4 * q + 3)
  have a5 := cum_le (R := R) hL (4 * q + 4)
  obtain ⟨b1, b2, b3, b0⟩ := s385 h hρ hq
  have p {x y : Nat} (hx : x ≤ 16384) (hy : y ≤ 16384) := pack_lo (x := x) (y := y) (by omega) (by omega)
  have c1 : ad (hst R L (4 * q + 1)) (hst R L (4 * q)) = hst R L (4 * q + 1) + hst R L (4 * q) := ad_eq (by omega)
  have c2 : ad (hst R L (4 * q + 2)) (hst R L (4 * q + 1) + hst R L (4 * q)) = hst R L (4 * q + 2) + (hst R L (4 * q + 1) + hst R L (4 * q)) := ad_eq (by omega)
  have c3 : ad (hst R L (4 * q + 3)) (hst R L (4 * q + 2) + (hst R L (4 * q + 1) + hst R L (4 * q))) = hst R L (4 * q + 3) + (hst R L (4 * q + 2) + (hst R L (4 * q + 1) + hst R L (4 * q))) := ad_eq (by omega)
  have e0 : ad (hst R L (4 * q)) (cum R L (4 * q)) = cum R L (4 * q + 1) := (ad_eq (by omega)).trans (by omega)
  have e1 : ad (hst R L (4 * q + 1) + hst R L (4 * q)) (cum R L (4 * q)) = cum R L (4 * q + 2) := (ad_eq (by omega)).trans (by omega)
  have e2 : ad (hst R L (4 * q + 2) + (hst R L (4 * q + 1) + hst R L (4 * q))) (cum R L (4 * q)) = cum R L (4 * q + 3) := (ad_eq (by omega)).trans (by omega)
  have e3 : ad (hst R L (4 * q + 3) + (hst R L (4 * q + 2) + (hst R L (4 * q + 1) + hst R L (4 * q)))) (cum R L (4 * q)) = cum R L (4 * q + 4) := (ad_eq (by omega)).trans (by omega)
  have f0 : sb L (cum R L (4 * q)) = L - cum R L (4 * q) := sb_eq (by omega) (by omega)
  have f1 : sb L (cum R L (4 * q + 1)) = L - cum R L (4 * q + 1) := sb_eq (by omega) (by omega)
  have f2 : sb L (cum R L (4 * q + 2)) = L - cum R L (4 * q + 2) := sb_eq (by omega) (by omega)
  have f3 : sb L (cum R L (4 * q + 3)) = L - cum R L (4 * q + 3) := sb_eq (by omega) (by omega)
  have f4 : sb L (cum R L (4 * q + 4)) = L - cum R L (4 * q + 4) := sb_eq (by omega) (by omega)
  have g1 : ad (hst R L (4 * q + 1)) (L - cum R L (4 * q + 2)) = L - cum R L (4 * q + 1) := (ad_eq (by omega)).trans (by omega)
  have g2 : ad (hst R L (4 * q + 2)) (L - cum R L (4 * q + 3)) = L - cum R L (4 * q + 2) := (ad_eq (by omega)).trans (by omega)
  have g3 : ad (hst R L (4 * q + 3)) (L - cum R L (4 * q + 4)) = L - cum R L (4 * q + 3) := (ad_eq (by omega)).trans (by omega)
  rw [c1, c2, c3, e0, e1, e2, e3, f0, f1, f2, f3, f4, g1, g2, g3, b0, b1, b2, b3, (p (hst_le _ _ _) (hst_le _ _ _)).1, (p (hst_le _ _ _) (hst_le _ _ _)).2, (p (hst_le _ _ _) (hst_le _ _ _)).1, (p (hst_le _ _ _) (hst_le _ _ _)).2, win0 h _ (rk0 h hρ), Nat.zero_add,
    cnd_eq hL rfl rfl, cnd_eq hL rfl rfl, cnd_eq hL rfl rfl, cnd_eq hL rfl rfl]
  rfl

theorem mid4 {n F B L : Nat} {M : Mem} {Ts : Nat → Tree} {R : Nat → Nat → Nat} (hL : 2048 < L ∧ L ≤ 16384) (hM : Summed k d ρ (blk h hρ 0) L R M)
    (hT : ∀ q < 1024, Ts q = (tree3 (t := th h (blk h hρ 0) q) F L R q).next [])
    (next : ∀ M Ts b, Found k d ρ (blk h hρ 0) L R b M → (∀ q < 1024, Ts q = (T534' (t := th h (blk h hρ 0) q) ⟨F, L, R q⟩).next []) → Solo h hρ (B + 25) n 4 M Ts) :
    Solo h hρ (B + 25) (n + 1) 3 M Ts := by
  obtain ⟨thr, ht, hthr⟩ := thr_exists (R := R) hL.1 hL.2
  let lg (q : Nat) := puts4 (blk h hρ 0) L R (4 * q) ++ puts4 (blk h hρ 0) L R (4 * q + 1) ++ puts4 (blk h hρ 0) L R (4 * q + 2) ++ puts4 (blk h hρ 0) L R (4 * q + 3)
  have hlg {q : Nat} {x} (hx : x ∈ lg q) : x ∈ puts4 (blk h hρ 0) L R thr ∧ q = thr / 4 := by
    have go {b} (hx : x ∈ puts4 (blk h hρ 0) L R b) : b = thr := by unfold puts4 at hx; split at hx; exacts [thr_unique ‹_› hthr, by cases hx]
    simp only [lg, List.mem_append] at hx
    rcases hx with ((hx | hx) | hx) | hx <;> have := go hx <;> exact ⟨this ▸ hx, by clear hx; omega⟩
  have hp4 : puts4 (blk h hρ 0) L R thr = [.put (wd (blk h hρ 0) 144) thr, .put (wd (blk h hρ 0) 148) (L - cum R L (thr + 1)), .put (wd (blk h hρ 0) 152) (hst R L thr), .put (wd (blk h hρ 0) 156) 0] := by unfold puts4; rw [ite_eq_left hthr]
  have hmem {x} (hx : x ∈ puts4 (blk h hρ 0) L R thr) : ∃ i < 4, ∃ v, x = .put (wd (blk h hρ 0) (144 + 4 * i)) v ∧ v = [thr, L - cum R L (thr + 1), hst R L thr, 0].getD i 0 := by
    rw [hp4] at hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [⟨0, by omega, _, rfl, by simp⟩, ⟨1, by omega, _, rfl, by simp⟩, ⟨2, by omega, _, rfl, by simp⟩, ⟨3, by omega, _, rfl, by simp⟩]
  refine Solo.phase h hρ (R := fun _ l => ∃ i < 4, l ∈ wd (blk h hρ 0) (144 + 4 * i)) (A := fun _ => False) (B := B + 25)
    (fun q es T => es = lg q ∧ T = T534' (t := th h (blk h hρ 0) q) ⟨F, L, R q⟩) hM.toMid (fun _ h => h.elim) (fun q hq => ?_) (fun w hw => ?_) ?_ (fun es fin Ts' hP _ => ?_) fun es fin Ts' M' hP hf hM' hs hput htick => ?_
  · rw [hT q hq]
    unfold tree3
    rw [T488_next]
    have f {c a : Nat} {vs : List Nat} {X : Tree} (ha : a = win k (th h (blk h hρ 0) q) + 1424) (hv : vs.length = 4) (hX : Free (env k d (th h (blk h hρ 0) q)) (mem0 k d) (Given k) (fun l => ∃ i < 4, l ∈ wd (blk h hρ 0) (144 + 4 * i)) (fun _ => False) [] (0 + 1024 * 0) 0 X) :
        Free (env k d (th h (blk h hρ 0) q)) (mem0 k d) (Given k) (fun l => ∃ i < 4, l ∈ wd (blk h hρ 0) (144 + 4 * i)) (fun _ => False) [] (0 + 1024 * 0) 0 (fnd c a vs X) :=
      Free.br' (fun _ => Free.st' (st_into h hρ (o := 144) (by rw [ha, win0 h _ (rk0 h hρ)]) (by omega) (by omega) (by rw [hv]) fun i hi l hl => ⟨i, by omega, hl⟩) fun _ => hX) fun _ => hX
    exact .inr (.inl ⟨trivial, fun a _ => .inr (.inl ⟨trivial, fun a _ => f rfl rfl (f rfl rfl (f rfl rfl (f rfl rfl (id534 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _))))⟩)⟩)
  · have hq0 {q : Nat} (hq : q < 32) : 32 * w + q < 1024 := by omega
    let V (q : Nat) := if q % 32 < w then cum R L (128 * (q % 32) + 128) - cum R L (128 * (q % 32)) else 0
    have hV (q : Nat) : V q < 2 ^ 32 := by have := cum_le (R := R) hL.2 (128 * (q % 32) + 128); simp only [V]; split <;> omega
    let K (q : Nat) (a : List Nat) : Tree := by
      exact (fun y => fnd (cnd L (ad (hst R L (4 * q)) y) (sb L y)) (win k (th h (blk h hρ 0) q) + 1424) [v54 k (th h (blk h hρ 0) q), sb L (ad (hst R L (4 * q)) y), bits (AluOp.apply (.pack 32) [hst R L (4 * q), hst R L (4 * q + 1)]) (0 * 32) 32, 0] <|
        fnd (cnd L (ad (ad (hst R L (4 * q + 1)) (hst R L (4 * q))) y) (ad (hst R L (4 * q + 1)) (sb L (ad (ad (hst R L (4 * q + 1)) (hst R L (4 * q))) y)))) (win k (th h (blk h hρ 0) q) + 1424) [v178 k (th h (blk h hρ 0) q), sb L (ad (ad (hst R L (4 * q + 1)) (hst R L (4 * q))) y), bits (AluOp.apply (.pack 32) [hst R L (4 * q), hst R L (4 * q + 1)]) (1 * 32) 32, 0] <|
        fnd (cnd L (ad (ad (hst R L (4 * q + 2)) (ad (hst R L (4 * q + 1)) (hst R L (4 * q)))) y) (ad (hst R L (4 * q + 2)) (sb L (ad (ad (hst R L (4 * q + 2)) (ad (hst R L (4 * q + 1)) (hst R L (4 * q)))) y)))) (win k (th h (blk h hρ 0) q) + 1424) [v184 k (th h (blk h hρ 0) q), sb L (ad (ad (hst R L (4 * q + 2)) (ad (hst R L (4 * q + 1)) (hst R L (4 * q)))) y), bits (AluOp.apply (.pack 32) [hst R L (4 * q + 2), hst R L (4 * q + 3)]) (0 * 32) 32, 0] <|
        fnd (cnd L (ad (ad (hst R L (4 * q + 3)) (ad (hst R L (4 * q + 2)) (ad (hst R L (4 * q + 1)) (hst R L (4 * q))))) y) (ad (hst R L (4 * q + 3)) (sb L (ad (ad (hst R L (4 * q + 3)) (ad (hst R L (4 * q + 2)) (ad (hst R L (4 * q + 1)) (hst R L (4 * q))))) y)))) (win k (th h (blk h hρ 0) q) + 1424) [v190 k (th h (blk h hρ 0) q), sb L (ad (ad (hst R L (4 * q + 3)) (ad (hst R L (4 * q + 2)) (ad (hst R L (4 * q + 1)) (hst R L (4 * q))))) y), bits (AluOp.apply (.pack 32) [hst R L (4 * q + 2), hst R L (4 * q + 3)]) (1 * 32) 32, 0] (T534' (t := th h (blk h hρ 0) q) ⟨F, L, R q⟩))
        (ad (sb (part R L 32 q) (ad (hst R L (4 * q + 3)) (ad (hst R L (4 * q + 2)) (ad (hst R L (4 * q + 1)) (hst R L (4 * q)))))) (a.getD 0 0))
    refine .run (n := B + 24) (fun q es T => es = [] ∧ T = .act (.coll 440 (V (32 * w + q)) (reduxF (.add 32) 0)) (K (32 * w + q))) (fun q hq => ?_) fun es Ts' hP => ?_
    · rw [hT _ (hq0 hq)]
      unfold tree3
      rw [T488_next]
      have hq1 := hq0 hq
      have hqw : (32 * w + q) / 32 = w := by omega
      generalize 32 * w + q = q' at *
      refine Lw.ldS h hρ (n := B + 23) (x := fun _ => cum R L (128 * (q' % 32) + 128) - cum R L (128 * (q' % 32))) (adr421 h hρ hq1) (by simp <;> omega) (by simp) (by simp <;> omega) (fun i hi => ⟨?_, by have := cum_le (R := R) hL.2 (128 * (q' % 32) + 128); omega⟩) (fun i hi l hl => ⟨⟨rd0_own h (wd_own hl), fun _ _ => id, id, by simp, fun t' ht' _ ⟨j, hj, hr⟩ => ?_⟩, by simp⟩) (.stop ⟨rfl, ?_⟩ rfl)
      · obtain rfl : i = 0 := by simpa using hi
        exact hM.warp (q' % 32) (by omega)
      · obtain rfl : i = 0 := by simpa using hi
        exact wd_disj (o := 160 + 4 * (q' % 32) + 4 * 0) (o' := 144 + 4 * j) (by omega) l hl hr
      · have hv : v423 k (th h (blk h hρ 0) q') = ind (q' % 32 < w) := by
          rw [v423, lane47 h hρ hq1, warp48 h hρ hq1, hqw]; exact c_ltu h hρ (by omega) (by omega)
        have e1 : AluOp.apply .selp [((List.range 1).map fun _ => cum R L (128 * (q' % 32) + 128) - cum R L (128 * (q' % 32))).getD 0 0, 0, v423 k (th h (blk h hρ 0) q')] % 2 ^ 32 = V q' := by
          rw [hv, a_sel_ind]
          exact Nat.mod_eq_of_lt (hV q')
        exact congrArg (fun x => Tree.act (.coll 440 x (reduxF (.add 32) 0)) (K q')) e1
    · refine .coll (n := B + 23) (s := 440) (arg := V) (f := fun _ => reduxF (.add 32) 0) (K := K) (x := fun _ => cum R L (128 * w)) (fun q hq => (hP q hq).2) (fun q hq => ?_) fun T1 h1 => ?_
      · rw [redux_add]
        have := sum_warps (fun i => cum R L (128 * i)) (fun i => cum_mono (by omega)) (by simp [cum_zero]) w 32
        rw [show min 32 w = w by omega] at this
        have hlt := cum_le (R := R) hL.2 (128 * w)
        have e : ((List.range 32).map fun q => V (32 * w + q)) = (List.range 32).map fun i => if i < w then cum R L (128 * (i + 1)) - cum R L (128 * i) else 0 :=
          List.map_congr_left fun i hi => by simp only [V]; rw [show (32 * w + i) % 32 = i by have := List.mem_range.1 hi; omega, show 128 * i + 128 = 128 * (i + 1) by omega]
        rw [e, this, Nat.mod_eq_of_lt (by omega)]
      refine Ww.lanes (P := fun q es T => es = lg q ∧ T = T534' (t := th h (blk h hρ 0) q) ⟨F, L, R q⟩) (n := B + 22) (fun q hq => ?_) fun q es T hT => by rw [hT.2]; exact rfl
      rw [h1 q hq, (hP q hq).1]
      have hq1 := hq0 hq
      have hqw : (32 * w + q) / 32 = w := by omega
      generalize 32 * w + q = q' at *
      have hK : K q' [cum R L (128 * w)] = finder (t := th h (blk h hρ 0) q') F L R q' := by
        refine finder_eq h hρ hq1 hL.2 ?_
        have a1 : cum R L (4 * q' + 1) = _ := cum_succ _; have a2 : cum R L (4 * q' + 2) = _ := cum_succ (4 * q' + 1); have a3 : cum R L (4 * q' + 3) = _ := cum_succ (4 * q' + 2); have a4 : cum R L (4 * q' + 4) = _ := cum_succ (4 * q' + 3)
        have a5 := cum_le (R := R) hL.2 (4 * q' + 4)
        have a6 := cum_mono (R := R) (L := L) (show 128 * w ≤ 4 * q' by omega)
        have e1 : part R L 32 q' = cum R L (4 * q' + 4) - cum R L (128 * w) := by
          unfold part; rw [hqw, show 4 * max (q' + 1 - 32) (32 * w) = 128 * w by omega, show 4 * (q' + 1) = 4 * q' + 4 by omega]
        have c1 : ad (hst R L (4 * q' + 1)) (hst R L (4 * q')) = hst R L (4 * q' + 1) + hst R L (4 * q') := ad_eq (by omega)
        have c2 : ad (hst R L (4 * q' + 2)) (hst R L (4 * q' + 1) + hst R L (4 * q')) = hst R L (4 * q' + 2) + (hst R L (4 * q' + 1) + hst R L (4 * q')) := ad_eq (by omega)
        have c3 : ad (hst R L (4 * q' + 3)) (hst R L (4 * q' + 2) + (hst R L (4 * q' + 1) + hst R L (4 * q'))) = hst R L (4 * q' + 3) + (hst R L (4 * q' + 2) + (hst R L (4 * q' + 1) + hst R L (4 * q'))) := ad_eq (by omega)
        rw [c1, c2, c3, e1, List.getD_cons_zero, sb_eq (by omega) (by omega), ad_eq (by omega)]; omega
      rw [hK]
      have go {b : Nat} {es : List Eff} {X : Tree} {n : Nat} (hb : b < 4096) (hX : Lw (fun q => env k d (th h (blk h hρ 0) q)) M (fun t l => Rd0 k ρ (blk h hρ 0) l ∧ (true = true → 3 ≤ 1 → ¬False) ∧ ¬False ∧ l ∉ ([] : Fp) ∧ ∀ t' < 1024, t' ≠ t → ¬∃ i < 4, l ∈ wd (blk h hρ 0) (144 + 4 * i)) q' (fun es T => es = lg q' ∧ T = T534' (t := th h (blk h hρ 0) q') ⟨F, L, R q'⟩) n (es ++ puts4 (blk h hρ 0) L R b) X) :
          Lw (fun q => env k d (th h (blk h hρ 0) q)) M (fun t l => Rd0 k ρ (blk h hρ 0) l ∧ (true = true → 3 ≤ 1 → ¬False) ∧ ¬False ∧ l ∉ ([] : Fp) ∧ ∀ t' < 1024, t' ≠ t → ¬∃ i < 4, l ∈ wd (blk h hρ 0) (144 + 4 * i)) q' (fun es T => es = lg q' ∧ T = T534' (t := th h (blk h hρ 0) q') ⟨F, L, R q'⟩) (n + 1) es (fnd (ind (¬IsThr R L b)) 1424 [b, L - cum R L (b + 1), hst R L b, 0] X) := by
        refine Lw.br' (fun hc => ?_) fun hc => ?_
        · rw [ind_eq, not_not] at hc
          refine Lw.stS h hρ (o := 144) rfl (by simp) (by simp) (by simp) ?_
          convert hX using 2
          have := hst_le R L b; have := hL.2
          unfold puts4; rw [ite_eq_left hc]
          simp only [List.length_cons, List.length_nil, show List.range (0 + 1 + 1 + 1 + 1) = [0, 1, 2, 3] from rfl, List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ, Nat.mul_zero, Nat.add_zero, Nat.zero_mod]
          rw [Nat.mod_eq_of_lt (show b < 2 ^ 32 by omega), Nat.mod_eq_of_lt (show L - cum R L (b + 1) < 2 ^ 32 by omega), Nat.mod_eq_of_lt (show hst R L b < 2 ^ 32 by omega)]
        · rw [ind_ne] at hc
          have : es ++ puts4 (blk h hρ 0) L R b = es := by unfold puts4; rw [ite_eq_right hc, List.append_nil]
          rw [this] at hX; exact hX.mono (by omega)
      refine go (n := B + 21) (by omega) (go (n := B + 20) (by omega) (go (n := B + 19) (by omega) (go (n := B + 18) (by omega) (.stop ⟨rfl, rfl⟩ rfl))))
  · rintro q hq es T ⟨rfl, _⟩ y hy
    obtain ⟨i, hi, v, rfl, -⟩ := hmem (hlg hy).1
    exact ⟨wd_nodup, fun l hl => wd_own hl⟩
  · have ag {q q' : Nat} (hq : q < 1024) (hq' : q' < 1024) {x y} (hx : x ∈ es q) (hy : y ∈ es q') : Agree x y := by
      rw [(hP q hq).1] at hx; rw [(hP q' hq').1] at hy
      obtain ⟨i, hi, v, rfl, hv⟩ := hmem (hlg hx).1
      obtain ⟨i', hi', v', rfl, hv'⟩ := hmem (hlg hy).1
      by_cases he : i = i'
      · subst he; exact .inr ⟨rfl, hv.trans hv'.symm⟩
      · exact .inl (wd_disj (by omega))
    exact ⟨fun q hq q' hq' _ x hx y hy => ag hq hq' hx hy, fun q hq => List.pairwise_of_forall_mem_list fun x hx y hy => ag hq hq hx hy⟩
  · right
    have nw {o : Nat} (ho : o + 4 ≤ 144 ∨ 160 ≤ o) : ∀ l ∈ wd (blk h hρ 0) o, M' l = M l := fun l hl => hs l fun ⟨q, hq, x, hx, hl'⟩ => by
      rw [(hP q hq).1] at hx
      obtain ⟨i, hi, v, rfl, -⟩ := hmem (hlg hx).1
      exact wd_disj (o := o) (o' := 144 + 4 * i) (by omega) l hl hl'
    have here {o v : Nat} (hx : .put (wd (blk h hρ 0) o) v ∈ puts4 (blk h hρ 0) L R thr) : Holds4 M' (blk h hρ 0) o v := by
      have hx' : .put (wd (blk h hρ 0) o) v ∈ es (thr / 4) := by
        rw [(hP _ (by omega)).1]
        have : thr = 4 * (thr / 4) + thr % 4 := by omega
        rcases (by omega : thr % 4 = 0 ∨ thr % 4 = 1 ∨ thr % 4 = 2 ∨ thr % 4 = 3) with e | e | e | e <;> rw [e] at this <;> rw [this] at hx <;> simp only [lg, List.mem_append] <;> (try simp only [Nat.add_zero] at hx) <;> tauto
      exact fun j hj => hput _ (by omega) _ _ hx' j _ (by simp [wd, hj])
    refine ⟨⟨479, fun q hq => ?_⟩, fun Ts'' hT'' => next M' Ts'' thr ⟨hM', ⟨ht, hthr⟩, hM.above.same (nw (by omega)), hM.equal.same (nw (by omega)), here (by rw [hp4]; simp), here (by rw [hp4]; simp), here (by rw [hp4]; simp), here (by rw [hp4]; simp)⟩ fun q hq => ?_⟩
    · rw [(hP q hq).2]; unfold T534' T534; exact ⟨_, rfl⟩
    · rw [hT'' q hq, (hP q hq).2]
end
end Lachesis.TopK
