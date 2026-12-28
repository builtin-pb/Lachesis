import Kernels.TopK.S5
import Kernels.TopK.L4
import Kernels.TopK.R4

/-! # The third step where the margin's bin holds more than 2,048 and is not probed: SINGLE1 counts its keys and finds the least and the greatest -/

namespace Lachesis.TopK
open Front
noncomputable section
variable {k : KLaunch} {d : KDecoded}
variable [Behind]

/-- The least of block `r`'s keys in bin `b`, and the greatest; as told where there are none. -/
noncomputable def IsLo (k : KLaunch) (d : KDecoded) (ρ L b r m : Nat) : Prop := (∀ p < ln L r, sbn (val k d ρ L (st L r + p)) = b → m ≤ kp k d ρ L r p) ∧ (m = 2 ^ 32 - 1 ∨ ∃ p < ln L r, sbn (val k d ρ L (st L r + p)) = b ∧ m = kp k d ρ L r p)
noncomputable def IsHi (k : KLaunch) (d : KDecoded) (ρ L b r m : Nat) : Prop := (∀ p < ln L r, sbn (val k d ρ L (st L r + p)) = b → kp k d ρ L r p ≤ m) ∧ (m = 0 ∨ ∃ p < ln L r, sbn (val k d ρ L (st L r + p)) = b ∧ m = kp k d ρ L r p)

section
variable (h : Setup k d) {ρ : Nat} (hρ : ρ < rows k)
/-- What block `r` writes there: its own words but the places for what other blocks send, and what it sends. -/
def O7 (r : Nat) (l : Loc) : Prop := (∃ o, 32 ≤ o ∧ (o < 148352 ∨ 148416 ≤ o) ∧ l = sr (blk h hρ r) o) ∨ ∃ R < 8, ∃ o, (o = 148352 + 4 * r ∨ o = 148384 + 4 * r) ∧ l ∈ wd (blk h hρ R) o
include h hρ

omit [Behind] in
theorem o7_sr {r : Nat} (hr : r < 8) {l : Loc} (hl : O7 h hρ r l) : ∃ R < 8, ∃ o, 32 ≤ o ∧ l = sr (blk h hρ R) o := by
  rcases hl with ⟨o, h1, _, e⟩ | ⟨R, hR, o, ho, hl⟩
  · exact ⟨r, hr, o, h1, e⟩
  · obtain ⟨j, _, e⟩ := wd_mem.1 hl; exact ⟨R, hR, o + j, by omega, e⟩
omit [Behind] in
theorem o7_apart {r r' : Nat} (hr : r < 8) (hr' : r' < 8) (hne : r' ≠ r) (l : Loc) (h1 : O7 h hρ r l) (h2 : O7 h hρ r' l) : False := by
  have key {R R' o o' : Nat} (hR : R < 8) (hR' : R' < 8) (e : sr (blk h hρ R) o = sr (blk h hρ R') o') : R = R' ∧ o = o' := by
    simp only [sr, Loc.byte.injEq, Option.some.injEq, Prod.mk.injEq] at e; exact ⟨blk_inj h hρ hR hR' e.2.1.1, e.2.2⟩
  rcases h1 with ⟨o, _, h1, rfl⟩ | ⟨R, hR, o, ho, h1⟩ <;> rcases h2 with ⟨o', _, h2, e⟩ | ⟨R', hR', o', ho', h2⟩
  · exact hne (key hr hr' e).1.symm
  · obtain ⟨j, _, e⟩ := wd_mem.1 h2; have := (key hr hR' e).2; omega
  · obtain ⟨j, _, e'⟩ := wd_mem.1 h1; have := (key hR hr' (e'.symm.trans e)).2; omega
  · obtain ⟨j, _, e⟩ := wd_mem.1 h1; obtain ⟨j', _, e'⟩ := wd_mem.1 h2; have := (key hR hR' (e.symm.trans e')).2; omega
theorem o7_own {r : Nat} (hr : r < 8) : OwnO k (blk h hρ r) (O7 h hρ r) where
  own := fun o h1 h2 => .inl ⟨o, h1, .inl h2, rfl⟩
  given := fun l hl => by obtain ⟨_, _, _, _, rfl⟩ := o7_sr h hρ hr hl; exact not_given h (ρ := ρ) (.inl ⟨_, _, _, rfl⟩)
omit [Behind] in
theorem x03_given {r : Nat} (l : Loc) (hl : Given k l) : RdX k d h hρ (X03 k d h hρ) r l := by
  refine ⟨fun hm => hm.elim fun _ h2 => given_mine h hl h2.2, fun r' hr' hne hl' => ?_, .inl rfl⟩
  rcases hl' with ⟨v', u', o', rfl⟩ | ⟨R, _, h2 | h2 | h2⟩
  · exact not_given h (ρ := ρ) (.inl ⟨_, _, _, rfl⟩) hl
  · obtain ⟨_, _, rfl⟩ := wv_mem.1 h2; exact not_given h (ρ := ρ) (.inl ⟨_, _, _, rfl⟩) hl
  · obtain ⟨_, _, rfl⟩ := wd_mem.1 h2; exact not_given h (ρ := ρ) (.inl ⟨_, _, _, rfl⟩) hl
  · obtain ⟨_, _, rfl⟩ := wd_mem.1 h2; exact not_given h (ρ := ρ) (.inl ⟨_, _, _, rfl⟩) hl

theorem Lst.lo {L r b0 : Nat} {M : Mem} (hn : ln L r ≤ 65536) (hS : Lst k d h hρ r (fun q => mnL k d ρ L r b0 (gvs (ln L r) q)) (fun q => mxL k d ρ L r b0 (gvs (ln L r) q)) M) :
    ∃ lo hi, IsLo k d ρ L b0 r lo ∧ IsHi k d ρ L b0 r hi ∧ lo < 2 ^ 32 ∧ hi < 2 ^ 32 ∧ ∀ R < 8, Holds4 M (blk h hρ R) (148352 + 4 * r) lo ∧ Holds4 M (blk h hρ R) (148384 + 4 * r) hi := by
  obtain ⟨⟨lo, a1, ⟨q1, hq1, a2⟩, a3⟩, ⟨hi, b1, ⟨q2, hq2, b2⟩, b3⟩⟩ := hS
  have hC := gvs_cover hn
  have at' {p : Nat} (hp : p < ln L r) : ∃ q < 1024, p ∈ gvs (ln L r) q := by
    have := hC.perm.mem_iff.2 (List.mem_range.2 hp); obtain ⟨q, h1, h2⟩ := List.mem_flatMap.1 this; exact ⟨q, List.mem_range.1 h1, h2⟩
  refine ⟨lo, hi, ⟨fun p hp hb => ?_, ?_⟩, ⟨fun p hp hb => ?_, ?_⟩, a2 ▸ mnL_lt, b2 ▸ mxL_lt, fun R hR => ⟨a3 R hR, b3 R hR⟩⟩
  · obtain ⟨q, hq, h1⟩ := at' hp; exact Nat.le_trans (a1 q hq) (mnL_facts.1 p h1 hb)
  · rcases (mnL_facts (k := k) (d := d) (ρ := ρ) (L := L) (r := r) (b := b0) (l := gvs (ln L r) q1)).2 with e | ⟨p, h1, h2, h3⟩
    · exact .inl (a2.trans e)
    · exact .inr ⟨p, hC.lt hq1 h1, h2, a2.trans h3⟩
  · obtain ⟨q, hq, h1⟩ := at' hp; exact Nat.le_trans (mxL_facts.1 p h1 hb) (b1 q hq)
  · rcases (mxL_facts (k := k) (d := d) (ρ := ρ) (L := L) (r := r) (b := b0) (l := gvs (ln L r) q2)).2 with e | ⟨p, h1, h2, h3⟩
    · exact .inl (b2.trans e)
    · exact .inr ⟨p, hC.lt hq2 h1, h2, b2.trans h3⟩

/-- What thread `q` of block `r` goes on with there: a bin that is not probed, told as `y`; SINGLE1's round is the first, of all keys, and 2,048 are wanted but those above the bin. -/
noncomputable def sgO (k : KLaunch) (d : KDecoded) (h : Setup k d) {ρ : Nat} (hρ : ρ < rows k) (L b0 r q y : Nat) : SgA where
  s := st L r
  n := ln L r
  b0 := b0
  bz := bs' y
  pb := 0
  i := 0
  p := 0
  rm := 2048
  g := sg L r
  ab := 2048 - abv3 k d ρ L b0
  nl := 0
  bs := bsA (tb h hρ r q) (st L r)

/-- **SINGLE1's way**: each block has its scores counted by the first 11 bits of their keys, and every block the least and the greatest key of each block in the bin. -/
theorem step3c {F L N B n b0 : Nat} {M : Mem} {Ts : Nat → Nat → Tree} (hF : 16 ≤ F) (hL3 : L = len k ρ) (hL2 : 16384 < L ∧ L ≤ 2 ^ 19) (hb0 : b0 < 1024) (hbin : IsBin3 k d ρ L b0) (htot : 2048 < tot k d ρ L b0) (hp : ¬probed b0) (hM : Grp k d h hρ L M)
    (hh : ∀ R < 8, ∀ b < 1024, Holds4 M (blk h hρ R) (528 + 4 * b) (tot k d ρ L b)) (hT : ∀ r < 8, ∀ q < 1024, Ts r q = ((T2123 (t := tb h hρ r q) F L (st L r) (ln L r) (sg L r)).next []).next [])
    (next : ∀ M Ts, ∀ (lo hi : Nat → Nat) (bz : Nat → Nat → Nat), Grp k d h hρ L M → (∀ j < 8, IsLo k d ρ L b0 j (lo j) ∧ IsHi k d ρ L b0 j (hi j) ∧ lo j < 2 ^ 32 ∧ hi j < 2 ^ 32) →
      (∀ R < 8, ∀ j < 8, Holds4 M (blk h hρ R) (148352 + 4 * j) (lo j) ∧ Holds4 M (blk h hρ R) (148384 + 4 * j) (hi j)) → (∀ R < 8, ∀ t < 2048, Holds4 M (blk h hρ R) (528 + 4 * t) (num (ln L R) fun p => kp k d ρ L R p / 2 ^ 21 = t)) →
      (∀ r < 8, ∀ q < 1024, cvB.gives [bh b0] (bz r q) = true ∧ Ts r q = sg0 k d h hρ r F q (sgO k d h hρ L b0 r q (bz r q))) → Row h hρ (N + 6) (B + 328) false n M Ts) :
    Row h hρ (N + 6) (B + 328) false (n + 1) M Ts := by
  have hO (r : Nat) (hr : r < 8) (l : Loc) (hl : O7 h hρ r l) : (M l).plain := by
    obtain ⟨R, hR, o, ho, rfl⟩ := o7_sr h hρ hr hl
    exact hM.plain R hR _ ⟨_, _, _, rfl⟩ fun o' h' e => by have := sr_inj e; omega
  let Te (r q bz : Nat) : Tree := (sgO k d h hρ L b0 r q bz).on (T12156 (t := tb h hρ r q) F)
  have hTe (r q bz : Nat) : ∃ K K', Te r q bz = .act (.arr 5314) K ∧ K [] = .act (.await 5315) K' := ⟨_, _, rfl, rfl⟩
  refine step3 h hρ (N := N + 4) (B := B + 319) (O := O7 h hρ) (X := X03 k d h hρ) hL2 hb0 hbin hM hh hT (fun r hr => o7_own h hρ hr) hO (fun r hr r' hr' hne l h1 h2 => o7_apart h hρ hr hr' hne l h1 h2) (fun r hr => own_x03 h hρ hr) (.inl fun _ _ _ h => h)
    (fun r M' T' => (∀ l, O7 h hρ r l → (M' l).plain) ∧ (∀ p < 8 * ((ln L r + 7) / 8), ∀ j < 2, M' (sr (blk h hρ r) (17024 + 2 * p + j)) = .num (val k d ρ L (st L r + p) / 256 ^ j % 256)) ∧ (∀ t < 2048, Holds4 M' (blk h hρ r) (528 + 4 * t) (num (ln L r) fun p => kp k d ρ L r p / 2 ^ 21 = t)) ∧
      Lst k d h hρ r (fun q => mnL k d ρ L r b0 (gvs (ln L r) q)) (fun q => mxL k d ρ L r b0 (gvs (ln L r) q)) M' ∧ ∀ q < 1024, ∃ y, cvB.gives [bh b0] y = true ∧ T' q = Te r q y)
    (fun r hr M1 T1 hp1 hM1 hT1 => ?_) fun Ms Ts' hFn => ⟨fun r hr => ⟨5314, fun q hq => by obtain ⟨y, _, e⟩ := (hFn r hr).2.2.2.2 q hq; rw [e]; exact hTe r q y⟩, fun M' h1 h2 Ts'' hT'' => ?_⟩
  · have hln := ln_le (r := r) hL2.2
    refine .inr (rec3p h hρ (own_x03 h hρ hr) (o7_own h hρ hr) (B := B + 313) (by omega) hr hL3 hL2 hb0 hbin hM1 htot hp1 (fun o h1 h2 => .inl ⟨o, by unfold tb3 at h1; split at h1 <;> omega, by unfold tb3 at h2; rw [ite_eq_right hp] at h2; omega, rfl⟩) hT1 (fun h' => absurd h' hp) fun _ M2 T2 hp2 hM2 hT2 => ?_)
    choose! y hy hT2 using hT2
    refine cntS h hρ (B := B + 36) (n := N + 2) (b0 := b0) (cf := fun q => sgO k d h hρ L b0 r q (y q)) hF hr hL3 hL2 (by omega) (fun q _ => ⟨rfl, rfl, rfl, rfl⟩) hM2.given hp2 (fun t ht l hl => ?_) (fun l hl => x03_given h hρ (r := r) l hl) hM2.zero hT2 fun M3 T3 hp3 hk3 htb hT3 => ?_
    · exact ⟨(o7_own h hρ hr).wd (by omega) (by omega) hl, (own_x03 h hρ hr).wd (by omega) hl⟩
    refine Cta.least h hρ (N := N) (B := B + 308) (a := fun q => sgO k d h hρ L b0 r q (y q)) (mn := fun q => mnL k d ρ L r b0 (gvs (ln L r) q)) (mx := fun q => mxL k d ρ L r b0 (gvs (ln L r) q))
      hr (fun _ _ => mnL_lt) (fun _ _ => mxL_lt) hp3 (fun o h1 h2 => ⟨(o7_own h hρ hr).own o h1 h2, own_x03 h hρ hr o (.inl h2)⟩) (fun R hR o ho l hl => .inr ⟨R, hR, o, ho, hl⟩) hT3 fun M4 T4 hp4 hk4 hL4 hT4 => ⟨hp4, fun p hp j hj => ?_, fun t ht j hj => ?_, hL4, fun q hq => ⟨y q, hy q hq, hT4 q hq⟩⟩
    · rw [hk4 _ (fun o ho e => by have := sr_inj e; omega) fun R _ o ho hl => by obtain ⟨j', _, e⟩ := wd_mem.1 hl; simp only [sr, Loc.byte.injEq] at e; have := e.2.2; omega,
        hk3 _ fun t _ hl => by obtain ⟨j', _, e⟩ := wd_mem.1 hl; have := sr_inj e; omega]
      exact hM2.score p hp j hj
    · rw [hk4 _ (fun o ho e => by have := sr_inj e; omega) fun R _ o ho hl => by obtain ⟨j', _, e⟩ := wd_mem.1 hl; simp only [sr, Loc.byte.injEq] at e; have := e.2.2; omega]
      exact htb t ht j hj
  · have hG := grp3 h hρ hL2.2 hM (fun r hr => o7_own h hρ hr) (fun r hr => (hFn r hr).2.1) (fun r hr => (hFn r hr).1) h1 h2
    choose! lo hi e1 e2 e3 e4 e5 using fun j (hj : j < 8) => Lst.lo h hρ (ln_le (r := j) hL2.2) (hFn j hj).2.2.2.1
    choose! bz hb hT3 using fun r (hr : r < 8) => (hFn r hr).2.2.2.2
    refine next M' Ts'' lo hi bz hG (fun j hj => ⟨e1 j hj, e2 j hj, e3 j hj, e4 j hj⟩) (fun R hR j hj => ⟨?_, ?_⟩) (fun R hR t ht => ((hFn R hR).2.2.1 t ht).eq_of fun l hl hp => h1 R hR l ((o7_own h hρ hR).wd (by omega) (by omega) hl) hp) fun r hr q hq => ⟨hb r hr q hq, by rw [hT'' r hr q hq, hT3 r hr q hq]; rfl⟩
    · exact (e5 j hj R hR).1.eq_of fun l hl hp => h1 j hj l (.inr ⟨R, hR, _, .inl rfl, hl⟩) hp
    · exact (e5 j hj R hR).2.eq_of fun l hl hp => h1 j hj l (.inr ⟨R, hR, _, .inr rfl, hl⟩) hp
end
end
end Lachesis.TopK
#print axioms Lachesis.TopK.step3c
