import Kernels.TopK.N9
import Kernels.TopK.S7

/-! # A long row whose bin is not probed, from the third step to the end -/

namespace Lachesis.TopK
open Front
noncomputable section
variable {k : KLaunch} {d : KDecoded}
variable [Behind]

omit [Behind] in
theorem sm8_congr {f g : Nat → Nat} (h : ∀ R < 8, f R = g R) : sm8 f = sm8 g := by
  unfold sm8; rw [h 0 (by omega), h 1 (by omega), h 2 (by omega), h 3 (by omega), h 4 (by omega), h 5 (by omega), h 6 (by omega), h 7 (by omega)]

omit [Behind] in
/-- The pivot's digits so far, put together. -/
theorem pv_dig {x a j s w : Nat} (hj : shT 0 j = s) (hs : s ≤ 32) (hx : x < 2 ^ w) (h2 : a * 2 ^ (s + w) + 2 ^ (s + w) ≤ 2 ^ 32) : AluOp.apply (.or 32) [AluOp.apply (.shl 32) [x, shT 0 j], a * 2 ^ (s + w)] = a * 2 ^ (s + w) + x * 2 ^ s := by
  have h3 : x * 2 ^ s < 2 ^ (s + w) := by rw [Nat.pow_add, Nat.mul_comm (2 ^ s)]; exact Nat.mul_lt_mul_of_pos_right hx (Nat.two_pow_pos s)
  rw [hj, a_shl, show Nat.min (s % 2 ^ 32) 32 = s by rw [Nat.mod_eq_of_lt (by omega)]; exact Nat.min_eq_left hs, a_or, Nat.mod_eq_of_lt (show x * 2 ^ s < 2 ^ 32 by omega), Nat.or_comm, or_add h3, Nat.mod_eq_of_lt (by omega)]
theorem pv_last {b x p : Nat} (hx : x < 1024) (h1 : p % 1024 = 0) (h2 : p + 1024 ≤ 2 ^ 32) : (AluOp.add 32).apply [(AluOp.or 32).apply [(AluOp.shl 32).apply [x, shT 0 2], p], AluOp.selp.apply [b, 0, 0]] = p + x := by
  have e : AluOp.selp.apply [b, 0, 0] = 0 := rfl
  have e2 : shT 0 2 = 0 := by decide +kernel
  have := pv_dig (x := x) (a := p / 1024) (j := 2) (s := 0) (w := 10) e2 (by omega) hx (by omega)
  rw [show p / 1024 * 2 ^ (0 + 10) = p by omega] at this
  rw [this, e, a_add]; omega

section
variable (h : Setup k d) {ρ : Nat} (hρ : ρ < rows k)
include h hρ

omit h hρ in
/-- Where the least key of the bin's scores is the greatest, all others above it are of greater bins. -/
theorem one_pivot {L b0 : Nat} {lo hi : Nat → Nat} (hL2 : 16384 < L) (hb0 : b0 < 1024) (hbin : IsBin3 k d ρ L b0) (hlh : ∀ j < 8, IsLo k d ρ L b0 j (lo j) ∧ IsHi k d ρ L b0 j (hi j)) (heq : m8 min lo = m8 max hi) :
    pre (nA k d ρ L (m8 min lo)) 8 + (2048 - abv3 k d ρ L b0) = 2048 ∧ 0 < 2048 - abv3 k d ρ L b0 ∧ 2048 - abv3 k d ρ L b0 ≤ pre (tE k d ρ L (m8 min lo) (2048 - abv3 k d ρ L b0)) 8 := by
  have hA := among_bin (k := k) (d := d) (ρ := ρ) hL2 hb0 hbin
  have one {R p : Nat} (hR : R < 8) (hp : p < ln L R) (s : sbn (val k d ρ L (st L R + p)) = b0) : ek (val k d ρ L (st L R + p)) = m8 min lo := by
    have h1 := (hlh R hR).1.1 p hp s; have h2 := (hlh R hR).2.1 p hp s; have h3 := (m8_min lo).1 R hR; have h4 := (m8_max hi).1 R hR
    unfold kp at h1 h2; omega
  have hne : ∃ R < 8, ∃ p < ln L R, sbn (val k d ρ L (st L R + p)) = b0 := by
    by_contra hn
    have e : Cn k d ρ L (fun u => sbn u = b0) = sm8 fun _ => 0 := sm8_congr fun R hR => by
      unfold num; rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro p hp hs; exact hn ⟨R, hR, p, List.mem_range.1 hp, of_decide_eq_true hs⟩
    have := hA.pos; have := hA.le; rw [e] at this; simp only [sm8] at this; omega
  obtain ⟨R0, hR0, p0, hp0, s0⟩ := hne
  have e : pre (nA k d ρ L (m8 min lo)) 8 = Cn k d ρ L fun u => b0 < sbn u := (pre_sm8 (nA k d ρ L (m8 min lo))).trans (sm8_congr fun R hR => num_congr fun p hp => by
    rw [← one hR0 hp0 s0]
    exact above_one val_lt val_lt s0 fun s => (one hR hp s).trans (one hR0 hp0 s0).symm)
  exact ⟨e ▸ hA.sum, hA.pos, tE_ge (hA.le.trans (Cn_mono fun R hR p hp s => one hR hp s))⟩

/-- **A long row whose bin is not probed.** -/
theorem row_single {F L N B n b0 : Nat} {M : Mem} {Ts : Nat → Nat → Tree} {G G' : Nat → Nat → Option (List Nat)} (W : Wide6 k d h hρ F G G') (hF : 16 ≤ F) (hL3 : L = len k ρ) (hL2 : 16384 < L ∧ L ≤ 2 ^ 19) (hb0 : b0 < 1024) (hbin : IsBin3 k d ρ L b0) (htot : 2048 < tot k d ρ L b0) (hp : ¬probed b0) (hM : Grp k d h hρ L M)
    (hh : ∀ R < 8, ∀ b < 1024, Holds4 M (blk h hρ R) (528 + 4 * b) (tot k d ρ L b)) (hT : ∀ r < 8, ∀ q < 1024, Ts r q = ((T2123 (t := tb h hρ r q) F L (st L r) (ln L r) (sg L r)).next []).next []) :
    Row h hρ (N + 10) (B + 428) false (n + 9) M Ts := by
  refine clu_cast (by omega) (by omega) (step3c h hρ (N := N + 4) (B := B + 100) (n := n + 8) hF hL3 hL2 hb0 hbin htot hp hM hh hT fun M1 T1 lo hi bz hM1 hlh hw hH1 hT1 => ?_)
  by_cases heq : m8 min lo = m8 max hi
  · obtain ⟨p1, p2, p3⟩ := one_pivot (k := k) (d := d) (ρ := ρ) hL2.1 hb0 hbin (fun j hj => ⟨(hlh j hj).1, (hlh j hj).2.1⟩) heq
    refine clu_cast (by omega) (by omega) (same_row h hρ (N := N + 7) (B := B + 80) (n := n + 7) (a := fun r q => sgO k d h hρ L b0 r q (bz r q)) (rm := 2048 - abv3 k d ρ L b0) (by omega) hL2 hM1 (fun r hr j hj => (hw r hr j hj).1) (fun r hr j hj => (hw r hr j hj).2) (fun j hj => (hlh j hj).2.2) heq (fun _ _ _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩) (by omega) (by omega)
      (fun r hr q hq => by rw [(hT1 r hr q hq).2]; exact W.single r hr q hq _ _ _ _ _ _ _ _ _ _ _ _) (fun r hr q hq => (hT1 r hr q hq).2) fun M2 T2 hE hT2 => ?_)
    exact clu_cast (by omega) (by omega) (end204_row h hρ (N := N + 8) (B := B + 402) (n := n + 6) (by omega) hL2 (by omega) (by omega) hL3 p1 p3 hE (fun r hr q hq => by rw [hT2 r hr q hq]; exact W.last1 r hr q hq _ _ _ _) hT2)
  · obtain ⟨m, rfl⟩ : ∃ m, F = m + 3 := ⟨F - 3, by omega⟩
    refine clu_cast (by omega) (by omega) (differ_row h hρ (N := N + 8) (B := B + 408) (n := n + 7) (a := fun r q => sgO k d h hρ L b0 r q (bz r q)) (fun _ _ _ _ => ⟨rfl, rfl⟩) (by omega) hM1 (fun r hr j hj => (hw r hr j hj).1) (fun r hr j hj => (hw r hr j hj).2) (fun j hj => (hlh j hj).2.2) heq
      (fun r hr q hq => by rw [(hT1 r hr q hq).2]; exact W.single r hr q hq _ _ _ _ _ _ _ _ _ _ _ _) (fun r hr q hq => (hT1 r hr q hq).2) fun M2 T2 hM2 hk2 hT2 => ?_)
    have ht2 : ∀ R < 8, ∀ t < 2048, Holds4 M2 (blk h hρ R) (528 + 4 * t) (num (ln L R) fun p => kp k d ρ L R p / 2 ^ 21 = t) := fun R hR t ht => (hH1 R hR t ht).eq_of fun l _ hp => hk2 l hp
    have hT2 : ∀ r < 8, ∀ q < 1024, T2 r q = (((rsA (tb h hρ r q) (rsc r q (st L r) (ln L r) b0 (bs' (bz r q)) 0 (sg L r) (bsA (tb h hρ r q) (st L r)) 1) 0 0 2048 0 0 (T14632 (t := tb h hρ r q) (m + 3) (T12956 (t := tb h hρ r q) (m + 3) (m + 2))) 1).next []).next []).next [] := fun r hr q hq => (hT2 r hr q hq).trans rfl
    -- the first digit: 11 bits
    refine clu_cast (by omega) (by omega) (rs_sum_row h hρ (N := N + 9) (B := B + 414) (n := n + 6) (F := m + 3) (m := m + 2) (c1 := fun _ => 0) (c2 := fun _ => 0) (bz := fun r q => bs' (bz r q)) hL2.2 (fun R _ => (num_le _ _).trans (ln_le hL2.2)) hM2 ht2 hT2 fun M3 T3 hM3 hH3 _ hT3 => ?_)
    generalize hG0 : (fun t => sm8 fun R => num (ln L R) fun p => kp k d ρ L R p / 2 ^ 21 = t) = H at *
    have hH3 : ∀ R < 8, ∀ t < 2048, Holds4 M3 (blk h hρ R) (528 + 4 * t) (H t) := fun R hR t ht => by rw [← hG0]; exact hH3 R hR t ht
    obtain ⟨a1, a2, ⟨x, hx, hb⟩, a4⟩ := (among_all (k := k) (d := d) (ρ := ρ) hL2.1).round hL2.2 (f := fun u => ek u / 2 ^ 21) (H := H) (fun u hu _ => by have := ek_lt hu; omega)
      (fun u hu v hv _ _ he => Nat.div_le_div_right he) fun t _ => by rw [← hG0]; exact congrArg sm8 (funext fun R => num_congr fun p _ => ⟨fun h => ⟨trivial, h⟩, (·.2)⟩)
    have hA := a4 x hx hb
    have e1 : AluOp.apply (.or 32) [AluOp.apply (.shl 32) [x, shT 0 0], 0] = x * 2 ^ 21 := by
      have := pv_dig (x := x) (a := 0) (j := 0) (s := 21) (w := 11) (by decide +kernel) (by omega) (by omega) (by omega); rw [Nat.zero_mul, Nat.zero_add] at this; exact this
    refine clu_cast (by omega) (by omega) (mid_row h hρ (N := N + 4) (B := B + 337) (n := n + 5) (m := m + 1) (i := 0) (p := 0) (x := x) (bz := fun r q => bs' (bz r q)) (by omega) hL3 hL2 (by omega) a1 (by omega) hx hb (by rw [e1]; omega) hM3 hH3
      (fun r hr q hq => by rw [hT3 r hr q hq]; exact W.round r hr q hq _ _ _ _ _ _ _ Nat.one_ne_zero) hT3 fun M4 T4 hM4 hH4 hT4 => ?_)
    rw [e1] at hH4 hT4
    generalize 2048 - (cuH H 2048 - cuH H (x + 1)) = rm1 at *
    -- the second: 11 more
    refine clu_cast (by omega) (by omega) (rs_sum_row h hρ (N := N + 9) (B := B + 414) (n := n + 4) (c1 := fun _ => 0) (c2 := fun _ => 0) (bz := fun r q => bs' (bz r q)) hL2.2 (fun R _ => (num_le _ _).trans (ln_le hL2.2)) hM4 hH4 hT4 fun M5 T5 hM5 hH5 _ hT5 => ?_)
    generalize hG1 : (fun t => sm8 fun R => H3t k d ρ L R (0 + 1) (x * 2 ^ 21) t) = H' at *
    have hH5 : ∀ R < 8, ∀ t < 2048, Holds4 M5 (blk h hρ R) (528 + 4 * t) (H' t) := fun R hR t ht => by rw [← hG1]; exact hH5 R hR t ht
    obtain ⟨b1, b2, ⟨y, hy, hby⟩, b4⟩ := hA.round hL2.2 (f := fun u => ek u / 2 ^ 10 % 2 ^ 11) (H := H') (fun u hu _ => by omega)
      (fun u hu v hv ⟨_, h1⟩ ⟨_, h2⟩ he => by omega) fun t _ => by
        rw [← hG1]; exact congrArg sm8 (funext fun R => num_congr fun p _ => by unfold cd3 fd3 kp; simp only [dgS, dgW, Nat.zero_add, ite_true, true_and]; omega)
    have hB := b4 y hy hby
    have e2 : AluOp.apply (.or 32) [AluOp.apply (.shl 32) [y, shT 0 1], x * 2 ^ 21] = x * 2 ^ 21 + y * 2 ^ 10 :=
      pv_dig (x := y) (a := x) (j := 1) (s := 10) (w := 11) (by decide +kernel) (by omega) (by omega) (by omega)
    refine clu_cast (by omega) (by omega) (mid_row h hρ (N := N + 4) (B := B + 337) (n := n + 3) (m := m) (i := 1) (p := x * 2 ^ 21) (x := y) (bz := fun r q => bs' (bz r q)) (by omega) hL3 hL2 (by omega) b1 (by omega) hy hby (by rw [e2]; omega) hM5 hH5
      (fun r hr q hq => by rw [hT5 r hr q hq]; exact W.round r hr q hq _ _ _ _ _ _ _ Nat.one_ne_zero) hT5 fun M6 T6 hM6 hH6 hT6 => ?_)
    rw [e2] at hH6 hT6
    generalize rm1 - (cuH H' 2048 - cuH H' (y + 1)) = rm2 at *
    -- the last: 10
    refine clu_cast (by omega) (by omega) (rs_sum_row h hρ (N := N + 9) (B := B + 414) (n := n + 2) (c1 := fun _ => 0) (c2 := fun _ => 0) (bz := fun r q => bs' (bz r q)) hL2.2 (fun R _ => (num_le _ _).trans (ln_le hL2.2)) hM6 hH6 hT6 fun M7 T7 hM7 hH7 _ hT7 => ?_)
    generalize hG2 : (fun t => sm8 fun R => H3t k d ρ L R (1 + 1) (x * 2 ^ 21 + y * 2 ^ 10) t) = H'' at *
    have hH7 : ∀ R < 8, ∀ t < 2048, Holds4 M7 (blk h hρ R) (528 + 4 * t) (H'' t) := fun R hR t ht => by rw [← hG2]; exact hH7 R hR t ht
    obtain ⟨c1, c2, ⟨z, hz, hbz⟩, c4⟩ := hB.round hL2.2 (f := fun u => ek u % 2 ^ 10) (H := H'') (fun u hu _ => by omega)
      (fun u hu v hv ⟨⟨_, h1⟩, h3⟩ ⟨⟨_, h2⟩, h4⟩ he => by omega) fun t _ => by
        rw [← hG2]; exact congrArg sm8 (funext fun R => num_congr fun p _ => by unfold cd3 fd3 kp; simp only [dgS, dgW, true_and, show ¬(1 + 1 = 1) by omega, ite_false]; omega)
    have hC := c4 z hz hbz
    have hz2 : z < 1024 := by obtain ⟨u, _, ⟨_, h1⟩⟩ := Cn_ex (Nat.lt_of_lt_of_le hC.pos hC.le); omega
    obtain ⟨p1, p2, p3, p4, p5⟩ := hC.pivot (pv := x * 2 ^ 21 + y * 2 ^ 10 + z) fun u hu ⟨⟨⟨_, h1⟩, h2⟩, h3⟩ => by omega
    refine clu_cast (by omega) (by omega) (last_row h hρ (N := N + 4) (B := B + 80) (n := n + 1) (x := z) (c1 := fun _ => 0) (c2 := fun _ => 0) (bz := fun r q => bs' (bz r q)) (by omega) hL2 (by omega) rfl c1 (by omega) hz hbz (pv := x * 2 ^ 21 + y * 2 ^ 10 + z)
      (fun _ _ _ _ => pv_last hz2 (by omega) (by omega)) p4 rfl p2 p1 hM7 hH7 (fun r hr q hq => by rw [hT7 r hr q hq]; exact W.round r hr q hq _ _ _ _ _ _ _ Nat.one_ne_zero) hT7 fun M8 T8 hE hT8 => ?_)
    exact clu_cast (by omega) (by omega) (end409_row h hρ (N := N + 8) (B := B + 402) (n := n) (by omega) hL2 p2 p1 hL3 p3 p5 hE (fun r hr q hq => by rw [hT8 r hr q hq]; exact W.last r hr q hq _ _ _ _) hT8)
end
end
end Lachesis.TopK
#print axioms Lachesis.TopK.row_single
