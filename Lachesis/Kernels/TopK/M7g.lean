import Kernels.TopK.M7f

/-! # The radix rounds, one after another -/

namespace Lachesis.TopK
open Front
variable {k : KLaunch} {d : KDecoded}

/-! ## The candidates' digits against their keys -/

theorem dig_sh {K s sh : Nat} (hK : K < 2 ^ 32) (hs : s = sh) (h : sh ≤ 24) : dig K s = K / 2 ^ sh % 256 := by
  subst hs; rw [dig_eq, a_shr, Nat.mod_eq_of_lt hK, Nat.mod_eq_of_lt (show s < 2 ^ 32 by omega), show Nat.min s 32 = s from Nat.min_eq_left (by omega), Nat.shiftRight_eq_div_pow]
theorem div_agree {K K' n : Nat} (hK : K < 2 ^ 32) (hK' : K' < 2 ^ 32) (h : ∀ b < 32, n ≤ b → K.testBit b = K'.testBit b) : K / 2 ^ n = K' / 2 ^ n := by
  refine Nat.eq_of_testBit_eq fun i => ?_
  rw [Nat.testBit_div_two_pow, Nat.testBit_div_two_pow]
  by_cases hi : i + n < 32
  · exact h _ hi (by omega)
  · have hp : 2 ^ 32 ≤ 2 ^ (i + n) := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_lt_two_pow (by omega), Nat.testBit_lt_two_pow (by omega)]

/-- Where the first `f` bytes agree, the next byte decides. -/
theorem lt_of_dig {K K' f : Nat} (hK : K < 2 ^ 32) (hK' : K' < 2 ^ 32) (hf : f ≤ 3) (h : ∀ b < 32, 32 ≤ b + 8 * f → K.testBit b = K'.testBit b) (hd : K / 2 ^ (24 - 8 * f) % 256 < K' / 2 ^ (24 - 8 * f) % 256) : K < K' := by
  have := div_agree (n := 32 - 8 * f) hK hK' fun b hb h' => h b hb (by omega)
  interval_cases f <;> simp only [Nat.mul_zero, Nat.mul_one, Nat.reduceMul, Nat.reduceSub, Nat.reducePow, Nat.div_one] at * <;> omega
/-- Where the bytes before and after one agree, and it too, the keys are the same. -/
theorem eq_of_dig {K K' f l : Nat} (hK : K < 2 ^ 32) (hK' : K' < 2 ^ 32) (hf : f ≤ 3) (h : ∀ b < 32, 32 ≤ b + 8 * f ∨ b + 8 * l < 24 → K.testBit b = K'.testBit b) (hd : K / 2 ^ (24 - 8 * f) % 256 = K' / 2 ^ (24 - 8 * f) % 256) :
    ∀ b < 32, 32 ≤ b + 8 * (f + 1) ∨ b + 8 * l < 24 → K.testBit b = K'.testBit b := fun b hb h' => by
  by_cases h1 : 32 ≤ b + 8 * f ∨ b + 8 * l < 24
  · exact h b hb h1
  have e (X : Nat) : X.testBit b = (X / 2 ^ (24 - 8 * f) % 2 ^ 8).testBit (b - (24 - 8 * f)) := by
    rw [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, decide_eq_true (by omega), Bool.true_and]; congr 1; omega
  rw [e K, e K', show 2 ^ 8 = 256 from rfl, hd]

/-- **Where the rounds stand**: the places before `S.a` lead, the candidates still in question are the pool, and their keys differ at most in the bytes from `S.fb` to `S.lb`. -/
structure Fair (k : KLaunch) (d : KDecoded) (ρ : Nat) (C : Cand) (S : Rou) (f : Nat → Nat) (M : Mem) : Prop where
  lead : Lead k d ρ S.a f M
  pool : Pool k d ρ S.a f (fun j => j < 2048 ∧ C.ac j = 1) C.id
  key : ∀ j, j < 2048 ∧ C.ac j = 1 → C.ke j = ek (sco k d ρ (C.id j))
  agree : ∀ i j, i < 2048 ∧ C.ac i = 1 → j < 2048 ∧ C.ac j = 1 → ∀ b < 32, 32 ≤ b + 8 * S.fb ∨ b + 8 * S.lb < 24 → (C.ke i).testBit b = (C.ke j).testBit b
  byte : S.fb ≤ S.lb ∧ S.lb ≤ 3 ∧ (S.s + 8 * S.fb) % 2 ^ 32 = 0 ∧ S.s < 2 ^ 32 ∧ (S.r + S.lb) % 2 ^ 32 = S.fb ∧ S.r < 2 ^ 32

/-- **A round**: the candidates of a higher digit go out; in the last round the places are then full, else those of the threshold's digit stay. -/
theorem Fair.step {ρ : Nat} {C : Cand} {S : Rou} {f : Nat → Nat} {M M' : Mem} {up dg : Nat} (hF : Fair k d ρ C S f M) (hfill : S.a + S.m = 2048) (hup : up < S.m) (keep : ∀ i < S.a, ∀ l ∈ outw k ρ i, M' l = M l)
    (hP : Picks (fun g v => M'.Has (outw k ρ g) v) C (ad S.s 24) S.a S.m up S.r dg) :
    (S.fb = S.lb → ∃ f, Lead k d ρ 2048 f M') ∧ (S.fb < S.lb → ∃ f, Fair k d ρ (C.nx (ad S.s 24) dg) (S.nx up) f M') := by
  obtain ⟨P, p1, p2, p3, p4⟩ := hP
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hF.byte
  have hs : ad S.s 24 = 24 - 8 * S.fb := by unfold ad; rw [a_add]; omega
  have lt {j : Nat} (hj : j < 2048 ∧ C.ac j = 1) : C.ke j < 2 ^ 32 := by rw [hF.key j hj]; exact ek_lt (sco_lt ..)
  have hd {j : Nat} (hj : j < 2048 ∧ C.ac j = 1) : dig (C.ke j) (ad S.s 24) = C.ke j / 2 ^ (24 - 8 * S.fb) % 256 := dig_sh (lt hj) hs (by omega)
  have less {i j : Nat} (hi : i < 2048 ∧ C.ac i = 1) (hj : j < 2048 ∧ C.ac j = 1) (h : dig (C.ke i) (ad S.s 24) < dig (C.ke j) (ad S.s 24)) : ek (sco k d ρ (C.id i)) < ek (sco k d ρ (C.id j)) := by
    rw [← hF.key i hi, ← hF.key j hj]
    exact lt_of_dig (lt hi) (lt hj) (by omega) (fun b hb h' => hF.agree i j hi hj b hb (.inl h')) (by rwa [← hd hi, ← hd hj])
  have same {i j : Nat} (hi : i < 2048 ∧ C.ac i = 1) (hj : j < 2048 ∧ C.ac j = 1) (h : dig (C.ke i) (ad S.s 24) = dig (C.ke j) (ad S.s 24)) := eq_of_dig (l := S.lb) (lt hi) (lt hj) (by omega) (hF.agree i j hi hj) (by rwa [← hd hi, ← hd hj])
  constructor
  · intro hl
    have hr : S.r = 0 := by omega
    have act {j : Nat} (hj : j < S.m) : (P j < 2048 ∧ C.ac (P j) = 1) ∧ dg ≤ dig (C.ke (P j)) (ad S.s 24) ∧ M'.Has (outw k ρ (S.a + j)) (C.id (P j)) := by
      by_cases h : j < up
      · obtain ⟨h1, h2, h3⟩ := p1 j h; exact ⟨⟨h1, h2.1⟩, h2.2.le, h3⟩
      · obtain ⟨h1, h2, h3⟩ := p3 hr j (by omega) hj; exact ⟨⟨h1, h2.1⟩, h2.2.ge, h3⟩
    have := hF.lead.choose (m := S.m) hF.pool keep (fun j hj => (act hj).1) (fun i hi j hj e => p4 i j (.inl ⟨hr, hi⟩) (.inl ⟨hr, hj⟩) e) (fun j hj => (act hj).2.2) fun j hj j' hj' hn => by
      have h1 : dig (C.ke j') (ad S.s 24) ≤ dg := Nat.le_of_not_lt fun h => by obtain ⟨i, hi, e⟩ := p2 j' hj'.1 ⟨hj'.2, h⟩; exact hn i (by omega) e
      rcases Nat.lt_or_eq_of_le (h1.trans (act hj).2.1) with h | h
      · exact (less hj' (act hj).1 h).le
      · rw [← hF.key _ hj', ← hF.key _ (act hj).1]
        refine le_of_eq (Nat.eq_of_testBit_eq fun b => ?_)
        by_cases hb : b < 32
        · exact same hj' (act hj).1 h b hb (by omega)
        · have hp : 2 ^ 32 ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) (by omega)
          have := lt hj'; have := lt (act hj).1
          rw [Nat.testBit_lt_two_pow (by omega), Nat.testBit_lt_two_pow (by omega)]
    rw [hfill] at this; exact ⟨_, this⟩
  · intro hl
    have ea : (S.nx up).a = S.a + up := (ad_eq (by omega)).trans (Nat.add_comm _ _)
    have nx {j : Nat} (hj : j < 2048 ∧ (C.nx (ad S.s 24) dg).ac j = 1) : (j < 2048 ∧ C.ac j = 1) ∧ dig (C.ke j) (ad S.s 24) = dg := by
      obtain ⟨h1, h2⟩ := hj; simp only [Cand.nx] at h2; split at h2
      · exact ⟨⟨h1, ‹_ ∧ _›.1⟩, ‹_ ∧ _›.2⟩
      · cases h2
    refine ⟨fun i => if i < S.a then f i else C.id (P (i - S.a)), ?_, ?_, fun j hj => hF.key j (nx hj).1, fun i j hi hj b hb h' => ?_, ?_⟩
    · rw [ea]
      exact hF.lead.choose (m := up) hF.pool keep (fun j hj => ⟨(p1 j hj).1, (p1 j hj).2.1.1⟩) (fun i hi j hj e => p4 i j (.inr hi) (.inr hj) e) (fun j hj => (p1 j hj).2.2) fun j hj j' hj' hn =>
        (less hj' ⟨(p1 j hj).1, (p1 j hj).2.1.1⟩ (lt_of_le_of_lt (Nat.le_of_not_lt fun h => by obtain ⟨i, hi, e⟩ := p2 j' hj'.1 ⟨hj'.2, h⟩; exact hn i hi e) (p1 j hj).2.1.2)).le
    · rw [ea]
      refine hF.pool.choose (fun j hj => (nx hj).1) (fun i hi => ⟨⟨(p1 i hi).1, (p1 i hi).2.1.1⟩, fun h => ?_⟩) fun j hj j' hj' hn hn' => (less hj' (nx hj).1 ?_).le
      · have := (nx h).2; have := (p1 i hi).2.1.2; omega
      · rw [(nx hj).2]
        refine lt_of_le_of_ne (Nat.le_of_not_lt fun h => by obtain ⟨i, hi, e⟩ := p2 j' hj'.1 ⟨hj'.2, h⟩; exact hn' i hi e) fun e => hn ⟨hj'.1, by simp only [Cand.nx]; rw [ite_eq_left ⟨hj'.2, e⟩]⟩
    · have hfb : (S.nx up).fb = S.fb + 1 := ad_eq (by omega)
      rw [hfb] at h'
      exact same (nx hi).1 (nx hj).1 ((nx hi).2.trans (nx hj).2.symm) b hb h'
    · have hfb : (S.nx up).fb = S.fb + 1 := ad_eq (by omega)
      rw [hfb]
      simp only [Rou.nx, ad, a_add]; omega

theorem Fair.same {ρ : Nat} {C : Cand} {S : Rou} {f : Nat → Nat} {M M' : Mem} (hF : Fair k d ρ C S f M) (h : ∀ i < 2048, ∀ l ∈ outw k ρ i, M' l = M l) (ha : S.a ≤ 2048) : Fair k d ρ C S f M' :=
  ⟨⟨fun i hi => (hF.lead.word i hi).mono fun l hl b hb => (h i (by omega) l hl).trans hb, hF.lead.lt, hF.lead.inj, hF.lead.top⟩, hF.pool, hF.key, hF.agree, hF.byte⟩

attribute [local irreducible] cntD cumD allD two
section
variable (h : Setup k d) {ρ : Nat} (hρ : ρ < rows k)
include h hρ

theorem Solo.done {B n b : Nat} {M : Mem} {Ts : Nat → Tree} (hT : ∀ q < 1024, Ts q = .done) (hW : Won k d ρ M) : Solo h hρ B n b M Ts := by
  cases n
  · exact ⟨.inl hT, hT, hW⟩
  · exact .inl ⟨.inl hT, hT, hW⟩

theorem Rok.nx {C : Cand} {S : Rou} {s dg : Nat} (hR : Rok C S) (hdg : IsDg C s S.m dg) : Rok (C.nx s dg) (S.nx (allD C - cumD C s (dg + 1))) := by
  have hal := allD_le C
  have h1 := hR.fill; have h2 := hR.some; have h3 := hR.left
  have h4 := cumD_succ C s dg
  have h5 := cumD_le C s (dg + 1)
  obtain ⟨h6, h7⟩ := hdg
  have ea : (S.nx (allD C - cumD C s (dg + 1))).a = (allD C - cumD C s (dg + 1)) + S.a := ad_eq (by omega)
  have em : (S.nx (allD C - cumD C s (dg + 1))).m = S.m - (allD C - cumD C s (dg + 1)) := sb_eq (by omega) (by omega)
  have e2 : allD (C.nx s dg) = cntD C s dg := by
    unfold allD cntD
    congr 1; funext j
    simp only [Cand.nx]; split <;> split <;> omega
  refine ⟨fun j _ => by simp only [Cand.nx]; split <;> omega, hR.id, ?_, ?_, ?_⟩
  · rw [ea, em]; omega
  · rw [em]; omega
  · rw [em, e2]; omega

/-- What a number of rounds asks, from the clearing of the counts on. -/
def Rounds (h : Setup k d) {ρ : Nat} (hρ : ρ < rows k) (F B n j : Nat) : Prop := ∀ (b N : Nat) (C : Cand) (S : Rou) (f : Nat → Nat) (M : Mem) (Ts : Nat → Tree), Rok C S → Fair k d ρ C S f M → 0 < j → S.fb + j = S.lb + 1 → S.lb < 2 ^ 31 → j ≤ N → Mid k d ρ (blk h hρ 0) M → Holds4 M (blk h hρ 0) 0 0 →
    (∀ q < 1024, Ts q = hd (th h (blk h hρ 0) q) F N C q S) → Solo h hρ (B + 46) (6 * j + n) b M Ts

/-- A round with its counts cleared, and those after it. -/
theorem round_from {F B n j b N : Nat} {C : Cand} {S : Rou} {f : Nat → Nat} {W M1 : Mem} {T1 : Nat → Tree} (ih : Rounds h hρ F B n j) (hR : Rok C S) (hF : Fair k d ρ C S f W) (hj : S.fb + (j + 1) = S.lb + 1) (hlb : S.lb < 2 ^ 31) (hN : j ≤ N) (hM1 : DZero k d ρ (blk h hρ 0) W M1)
    (hT1 : ∀ q < 1024, T1 q = (t1525 (th h (blk h hρ 0) q) F N C q S).next []) : Solo h hρ (B + 46) (6 * j + n + 5) b M1 T1 := by
  refine radix2 h hρ hR hM1 hT1 fun M2 T2 hM2 hT2 => ?_
  refine radix3 h hρ hM2 hT2 fun M3 T3 hM3 hT3 => ?_
  refine radix4 h hρ hR hM3 hT3 fun M4 T4 dg hM4 hT4 => ?_
  refine radix5 h hρ hR hF.byte.2.2.2.2.2 hM4 hT4 fun M5 T5 hM5 hk5 hp5 hT5 => ?_
  have hR' := hR.nx h hρ hM4.dg.2
  have hst := hF.step (M' := M5) hR.fill hM4.dg.2.1 (fun i hi l hl => (hk5 i hi l hl).trans (hM4.out l (outw_mine h hρ (by have := hR.fill; omega) l hl))) hp5
  generalize allD C - cumD C (ad S.s 24) (dg + 1) = up at *
  refine stores1 h hρ (tau := false) (site := 3376) (on := fun _ => True) (ad_ := fun _ => 0) (val := fun _ => 0) (Tn := fun q => .act (.bar 3376) fun _ => br (gtU (ad S.fb 1) S.lb) (hd (th h (blk h hρ 0) q) F N (C.nx (ad S.s 24) dg) q (S.nx up)) .done) ⟨hM5, fun _ _ => rfl⟩ (fun q hq => ?_)
    (fun _ _ _ => by decide) (fun _ _ _ => by decide) (fun _ _ _ _ _ _ => .inl ⟨rfl, rfl⟩) (fun q _ => ⟨_, rfl⟩) fun M6 T6 hM6 _ hw6 hT6 => ?_
  · rw [hT5 q hq, t1672_next, win0 h _ (rk0 h hρ)]; rfl
  have hfb : ad S.fb 1 = S.fb + 1 := ad_eq (by omega)
  have hgt : gtU (ad S.fb 1) S.lb = ind (S.lb < S.fb + 1) := by rw [hfb, gtU, a_gtu, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  cases j with
  | zero =>
    refine Solo.done h hρ (fun q hq => ?_) ?_
    swap
    · obtain ⟨f', hl⟩ := hst.1 (by omega)
      exact (hl.won hl.len_le).mono fun i hi l hl b hb => (hM6.out l (outw_mine h hρ hi l hl)).trans hb
    rw [hT6 q hq]; change br _ _ _ = _
    rw [hgt, br_pos (ind_ne.2 (by omega))]
  | succ j =>
    obtain ⟨f', hF'⟩ := hst.2 (by omega)
    refine ih _ N _ _ f' _ _ hR' (hF'.same (fun i hi l hl => hM6.out l (outw_mine h hρ hi l hl)) (by have := hR'.fill; omega)) (by omega) (show ad S.fb 1 + (j + 1) = S.lb + 1 by rw [hfb]; omega) hlb (by omega) hM6.toMid (hw6 0 (by omega) trivial) fun q hq => ?_
    rw [hT6 q hq]; change br _ _ _ = _
    rw [hgt, br_zero (ind_eq.2 (by omega))]

theorem rounds {F B n : Nat} : ∀ j : Nat, Rounds h hρ F B n j
  | 0 => by unfold Rounds; intro _ _ _ _ _ _ _ _ _ h0; omega
  | j + 1 => by
    unfold Rounds; intro b N C S f M Ts hR hF _ hj hlb hN hM hz hT
    obtain ⟨N, rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
    rw [show 6 * (j + 1) + n = 6 * j + n + 5 + 1 by omega]
    -- clear the digits' counts
    refine stores1 h hρ (tau := true) (site := 3225) (on := fun q => q < 256) (ad_ := fun q => 144 + 4 * q) (val := fun _ => 0) (Tn := fun q => t1525 (th h (blk h hρ 0) q) F N C q S) ⟨hM, fun _ _ => rfl⟩ (fun q hq => ?_) (fun q _ hq => by beta_reduce at *; omega) (fun _ _ _ => by decide) (fun q _ q' _ _ _ => by beta_reduce; omega)
      (fun q _ => by unfold t1525 T1525; exact ⟨_, rfl⟩) fun M1 T1 hM1 hk1 hw1 hT1 => ?_
    · rw [hT q hq, hd_succ, (v1158_ h hρ hq).2.2, br_ind, adr1135 h hρ hq]
      change Tree.tau _ = Tree.tau _
      congr 1
      by_cases hc : 255 < q
      · rw [ite_eq_left hc, ite_eq_right (by omega)]
      · rw [ite_eq_right hc, ite_eq_left (by omega)]
    exact round_from h hρ (rounds j) hR hF hj hlb (by omega) ⟨hM1, fun b hb => hw1 b (by omega) hb, hk1 0 (fun q _ _ => by beta_reduce; omega) 0 hz⟩ hT1
end
end Lachesis.TopK
