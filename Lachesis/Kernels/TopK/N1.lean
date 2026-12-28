import Kernels.TopK.H8
import Kernels.TopK.S2

/-! # A step that sums a table over the blocks -/

namespace Lachesis.TopK
open Front
variable {k : KLaunch} {d : KDecoded}
variable [Behind]

omit [Behind] in
theorem Mp.stay {e : Env Reg Loc} {M1 : Mem} {I1 R : Loc → Prop} {G : Nat → Option (List Nat)} {L : List Nat} {T T' : Tree} (h : Mp e T T') (hT : Stay e M1 I1 R G L T') : Stay e M1 I1 R G L T := by
  rcases h with rfl | ⟨a, r', K, y, rfl, h1, h2, rfl⟩
  · exact hT
  · exact Stay.told h1 h2 hT

/-- **From glued memories on**: what a step's blocks leave of the row's group, where they write no input, no output and no score. -/
theorem Grp.glue (h : Setup k d) {ρ : Nat} (hρ : ρ < rows k) {L : Nat} {M M' : Mem} {Ms : Nat → Mem} {O : Nat → Loc → Prop} (hM : Grp k d h hρ L M) (hO : ∀ r < 8, ∀ l, O r l → (∃ v b u o, l = .byte v (some (b, u)) o) ∧ (Ms r l).plain ∧ ∀ R < 8, ∀ p < 8 * ((ln L R + 7) / 8), ∀ j < 2, l ≠ sr (blk h hρ R) (17024 + 2 * p + j))
    (k2 : ∀ r < 8, ∀ l, O r l → (Ms r l).plain → M' l = Ms r l) (k3 : ∀ l, (∀ r < 8, ¬O r l) → (M l).plain → M' l = M l) : Grp k d h hρ L M' := by
  have hp {l : Loc} (hl : (M l).plain) : (M' l).plain := by
    by_cases h1 : ∃ r < 8, O r l
    · obtain ⟨r, hr, h1⟩ := h1
      have hp := (hO r hr l h1).2.1
      rw [k2 r hr l h1 hp]; exact hp
    · rw [k3 l (fun r hr h2 => h1 ⟨r, hr, h2⟩) hl]; exact hl
  refine ⟨fun l hl => ?_, fun R hR l hl ho => hp (hM.plain R hR l hl ho), fun R hR p hp j hj => ?_, fun l hl => hp (hM.mine l hl)⟩
  · rw [k3 l (fun r hr hl' => by obtain ⟨_, _, _, _, rfl⟩ := (hO r hr l hl').1; exact not_given h (ρ := ρ) (.inl ⟨_, _, _, rfl⟩) hl) ?_, hM.given l hl]
    rw [hM.given l hl]; exact mem0_plain h hl
  · have e := hM.score R hR p hp j hj
    rw [k3 _ (fun r hr h2 => (hO r hr _ h2).2.2 R hR p hp j hj rfl) (by rw [e]; trivial)]; exact e

section
variable (h : Setup k d) {ρ : Nat} (hρ : ρ < rows k)
include h hρ

omit [Behind] in
theorem xsT_apart {o r r' : Nat} (h4 : o % 4 = 0) (hr : r < 8) (hr' : r' < 8) (hne : r' ≠ r) (l : Loc) (h1 : XsT k d h hρ o r l) (h2 : XsT k d h hρ o r' l) : False := by
  obtain ⟨R, hR, b, hb, h1⟩ := h1; obtain ⟨R', hR', b', hb', h2⟩ := h2
  exact wd_apart h hρ hR hR' (by omega) l h1 h2
omit [Behind] in
theorem xsT_shr {o r : Nat} (hr : r < 8) {l : Loc} (h1 : XsT k d h hρ o r l) : ∃ R < 8, ∃ i, o ≤ i ∧ i < o + 8192 ∧ l = sr (blk h hρ R) i := by
  obtain ⟨R, hR, b, hb, h1⟩ := h1; obtain ⟨j, hj, rfl⟩ := wd_mem.1 h1
  exact ⟨R, hR, _, by omega, by omega, rfl⟩

/-- **A cluster's step that sums a table** of 2,048 counts, from `o` on in every block, over the eight blocks. -/
theorem sum_row {o s1 s2 s L N B n : Nat} {H : Nat → Nat → Nat} {M : Mem} {Ts U End : Nat → Nat → Tree} (ho : o + 8192 ≤ 156416) (ho2 : o + 8192 ≤ 17024 ∨ 17024 + 131072 ≤ o) (hL2 : L ≤ 2 ^ 19) (h4 : o % 4 = 0) (hb : ∀ R b, H R b ≤ 65536) (hM : Grp k d h hρ L M) (hH : ∀ R < 8, ∀ b < 2048, Holds4 M (blk h hρ R) (o + 4 * b) (H R b))
    (hE : ∀ r < 8, ∀ q < 1024, ∃ K K', End r q = .act (.arr s) K ∧ K [] = .act (.await (s + 1)) K')
    (hT : ∀ r < 8, ∀ q < 1024, Mp (eb h hρ r q) (Ts r q) (sm1 s1 (q % 8 * 2 ^ 24 + (1280 + (o + 4 * (256 * r + q / 8)))) (q % 32) (U r q)))
    (hU : ∀ r < 8, ∀ q < 1024, Mp (eb h hρ r q) (U r q) (sm1 s2 (q % 8 * 2 ^ 24 + (1280 + (o + 4 * (256 * r + 128 + q / 8)))) (q % 32) (End r q)))
    (next : ∀ M' Ts', Grp k d h hρ L M' → (∀ R < 8, ∀ b < 2048, Holds4 M' (blk h hρ R) (o + 4 * b) (sm8 fun R => H R b)) → (∀ l, (∀ r < 8, ¬XsT k d h hρ o r l) → (M l).plain → M' l = M l) →
      (∀ r < 8, ∀ q < 1024, Ts' r q = ((End r q).next []).next []) → Row h hρ (N + 1) (B + 14) false n M' Ts') :
    Row h hρ (N + 1) (B + 14) false (n + 1) M Ts := by
  have hap : ∀ r < 8, ∀ r' < 8, r' ≠ r → ∀ l, XsT k d h hρ o r l → ¬XsT k d h hρ o r' l := fun r hr r' hr' hne l h1 h2 => xsT_apart h hρ h4 hr hr' hne l h1 h2
  refine ⟨XsT k d h hρ o, XsT k d h hρ o, fun _ _ _ => none, fun _ _ => [s1, s1 + 2, s1 + 4, s2, s2 + 2, s2 + 4, s], true, fun r M' Ts' => (∀ R < 8, ∀ b < 256, Holds4 M' (blk h hρ R) (o + 4 * (256 * r + b)) (sm8 fun R => H R (256 * r + b))) ∧ ∀ q < 1024, Ts' q = End r q, ?_⟩
  constructor
  · refine ⟨_, fun r hr q hq => ?_, .inl fun _ _ _ h => h⟩
    have one {s' b : Nat} {T : Tree} {L' : List Nat} (hb : b < 256) (hL : L' ≠ []) (hT : Stay (eb h hρ r q) (mem0 k d) (Given k) (XsT k d h hρ o r) (fun _ => none) L' T) : Stay (eb h hρ r q) (mem0 k d) (Given k) (XsT k d h hρ o r) (fun _ => none) (s' :: (s' + 2) :: (s' + 4) :: L') (sm1 s' (q % 8 * 2 ^ 24 + (1280 + (o + 4 * (256 * r + b)))) (q % 32) T) := by
      refine ⟨trivial, fun _ _ => ⟨rfl, _, .inl ⟨rfl, by simp⟩, fun _ => ⟨rfl, _, .inl ⟨rfl, by simp⟩, fun _ => ⟨rfl, _, .inl ⟨rfl, hL⟩, fun _ => ⟨fun fps he fp hf l hl => ?_, fun _ _ => hT⟩⟩⟩⟩⟩
      replace he : (eb h hρ r q).elems .cluster 4 1 _ = some fps := he
      rw [elems_cl h hρ (by omega) (by omega) (by omega)] at he
      cases he; rw [List.mem_singleton.1 hf] at hl; exact ⟨q % 8, by omega, b, hb, hl⟩
    refine (hT r hr q hq).stay (one (by omega) (by simp) ((hU r hr q hq).stay ?_))
    rw [Nat.add_assoc (256 * r)]
    refine one (by omega) (by simp) ?_
    obtain ⟨K, K', e, e'⟩ := hE r hr q hq; rw [e]; exact ⟨rfl, rfl, K', e'⟩
  · exact .inl rfl
  · intro r hr
    have hs1 {l : Loc} {r' : Nat} (hr' : r' < 8) (hl : XsT k d h hρ o r' l) : ¬Aw k ρ l := fun ⟨i, _, hm⟩ => by
      obtain ⟨_, _, _, _, _, rfl⟩ := xsT_shr h hρ hr' hl
      obtain ⟨_, _, e⟩ := mine_heap h hm; cases e
    exact Cta.mono (by omega) (sum2 h hρ (B := B) (D := Dl k (blk h hρ r)) hr ho h4 hb hH (fun l hl => ⟨hs1 hr hl, fun r' hr' hne hl' => xsT_apart h hρ h4 hr hr' hne l hl hl', .inl rfl⟩) ⟨s, hE r hr⟩ (hT r hr) (hU r hr))
  · exact hap
  · intro Ms Ts' hF
    refine .inr ⟨fun _ => rfl, fun r hr => ⟨s, fun q hq => by rw [(hF r hr).2 q hq]; exact hE r hr q hq⟩, ?_⟩
    obtain ⟨M', k1, k2, k3⟩ := glue hap Ms M
    refine ⟨M', k1, fun Ts'' hT'' => next M' Ts'' (hM.glue h hρ (Ms := Ms) (O := XsT k d h hρ o) (fun r hr l hl => ⟨?_, ?_, fun R hR p hp j hj e => ?_⟩) k2 k3) (fun R hR b hb => ?_) k3 fun r hr q hq => by rw [hT'' r hr q hq, (hF r hr).2 q hq]⟩
    · obtain ⟨_, _, _, _, _, rfl⟩ := xsT_shr h hρ hr hl; exact ⟨_, _, _, _, rfl⟩
    · obtain ⟨R', hR', b, hb, h1⟩ := hl
      obtain ⟨j, hj, rfl⟩ := wd_mem.1 h1
      rw [(hF r hr).1 R' hR' b hb j hj]; trivial
    · obtain ⟨_, _, i, h1, h2, e'⟩ := xsT_shr h hρ hr hl
      rw [e'] at e; have := ln_le (L := L) (r := R) hL2
      have : i = 17024 + 2 * p + j := by simp only [sr, Loc.byte.injEq] at e; exact e.2.2
      omega
    · have := (hF (b / 256) (by omega)).1 R hR (b % 256) (by omega)
      rw [show 256 * (b / 256) + b % 256 = b by omega] at this
      exact this.eq_of fun l hl hp => k2 (b / 256) (by omega) l ⟨R, hR, b % 256, by omega, by rwa [show 256 * (b / 256) + b % 256 = b by omega]⟩ hp
end
end Lachesis.TopK
#print axioms Lachesis.TopK.sum_row
