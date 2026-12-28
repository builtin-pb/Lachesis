import Kernels.TopK.N1
import Kernels.TopK.K1

/-! # The frame of the steps in which a block writes its own memory, and a word in each other's -/

namespace Lachesis.TopK
open Front
variable {k : KLaunch} {d : KDecoded}
variable [Behind]

section
variable (h : Setup k d) {ρ : Nat} (hρ : ρ < rows k)

/-- The words that block `r` sends round at the end; what it may write in such a step, and what it may load. -/
def Y6 (k : KLaunch) (d : KDecoded) (h : Setup k d) {ρ : Nat} (hρ : ρ < rows k) (r : Nat) (l : Loc) : Prop := ∃ R < 8, l ∈ wv (blk h hρ R) nmK (4 * r)
def O6 (k : KLaunch) (d : KDecoded) (h : Setup k d) {ρ : Nat} (hρ : ρ < rows k) (r : Nat) (l : Loc) : Prop := (∃ o, 32 ≤ o ∧ l = sr (blk h hρ r) o) ∨ Y6 k d h hρ r l
def Rd6 (k : KLaunch) (d : KDecoded) (h : Setup k d) {ρ : Nat} (hρ : ρ < rows k) (r : Nat) : Loc → Prop := RdX k d h hρ (fun r l => Shr (blk h hρ r) l ∨ Y6 k d h hρ r l) r
include h hρ

omit [Behind] in
theorem nmK_sr {R c o i : Nat} : sr c i ∉ wv (blk h hρ R) nmK o := fun hl => by
  obtain ⟨_, _, e⟩ := wv_mem.1 hl
  simp only [sr, Loc.byte.injEq] at e
  have nn := namesK; simp only [List.nodup_cons, List.mem_cons, not_or] at nn; exact nn.1.2.2.2.2.2.2.2.2.1 e.1.symm

omit [Behind] in
theorem o6_shr {r : Nat} (hr : r < 8) {l : Loc} (hl : O6 k d h hρ r l) : ∃ R < 8, Shr (blk h hρ R) l := by
  rcases hl with ⟨o, _, rfl⟩ | ⟨R, hR, hl⟩
  · exact ⟨r, hr, _, _, _, rfl⟩
  · obtain ⟨_, _, rfl⟩ := wv_mem.1 hl; exact ⟨R, hR, _, _, _, rfl⟩
theorem o6_apart {r r' : Nat} (hr : r < 8) (hr' : r' < 8) (hne : r' ≠ r) (l : Loc) (h1 : O6 k d h hρ r l) (h2 : O6 k d h hρ r' l) : False := by
  rcases h1 with ⟨o, _, rfl⟩ | ⟨R, hR, h1⟩ <;> rcases h2 with ⟨o', _, e⟩ | ⟨R', hR', h2⟩
  · simp only [sr, Loc.byte.injEq, Option.some.injEq, Prod.mk.injEq] at e; exact hne (blk_inj h hρ hr' hr e.2.1.1.symm)
  · exact nmK_sr h hρ h2
  · rw [e] at h1; exact nmK_sr h hρ h1
  · obtain ⟨_, _, rfl⟩ := wv_mem.1 h1; obtain ⟨_, _, e⟩ := wv_mem.1 h2
    simp only [Loc.byte.injEq] at e; have := e.2.2; omega
omit [Behind] in
theorem aw_shr {c : Nat} {l : Loc} (hl : Shr c l) : ¬Aw k ρ l := fun ⟨i, _, hm⟩ => by
  obtain ⟨_, _, _, rfl⟩ := hl; obtain ⟨_, _, e⟩ := mine_heap h hm; cases e
theorem rd6_sr {r : Nat} (hr : r < 8) (o : Nat) : Rd6 k d h hρ r (sr (blk h hρ r) o) := by
  refine ⟨aw_shr h hρ ⟨_, _, _, rfl⟩, fun r' hr' hne hl' => ?_, .inl rfl⟩
  rcases hl' with ⟨v', u', o', e⟩ | ⟨R, _, h2⟩
  · simp only [sr, Loc.byte.injEq, Option.some.injEq, Prod.mk.injEq] at e; exact hne (blk_inj h hρ hr' hr e.2.1.1.symm)
  · exact nmK_sr h hρ h2
omit [Behind] in
theorem rd6_given {r : Nat} (l : Loc) (hl : Given k l) : Rd6 k d h hρ r l := by
  refine ⟨fun hm => hm.elim fun _ h2 => given_mine h hl h2.2, fun r' hr' hne hl' => ?_, .inl rfl⟩
  rcases hl' with ⟨v', u', o', e⟩ | ⟨R, _, h2⟩
  · subst e; exact not_given h (ρ := ρ) (.inl ⟨_, _, _, rfl⟩) hl
  · obtain ⟨_, _, rfl⟩ := wv_mem.1 h2; exact not_given h (ρ := ρ) (.inl ⟨_, _, _, rfl⟩) hl

theorem Grp.o6 {L r : Nat} {M : Mem} (hr : r < 8) (hM : Grp k d h hρ L M) (l : Loc) (hl : O6 k d h hρ r l) : (M l).plain := by
  rcases hl with ⟨o, ho, rfl⟩ | ⟨R, hR, hl⟩
  · exact hM.plain r hr _ ⟨_, _, _, rfl⟩ fun o' h' e => by have := sr_inj e; omega
  · obtain ⟨j, hj, rfl⟩ := wv_mem.1 hl
    exact hM.plain R hR _ ⟨_, _, _, rfl⟩ fun o' h' e => nmK_sr h hρ (R := R) (o := 4 * r) (by rw [← e]; exact hl)
theorem Grp.s3 {L r : Nat} {M : Mem} (hr : r < 8) (hM : Grp k d h hρ L M) : S3 k d h hρ L r M := by
  refine ⟨hM.given, fun l hl => ?_, hM.score r hr⟩
  rcases hl with ⟨o, ho, rfl⟩ | ⟨v, u, o, rfl⟩ | ⟨R, hR, hl⟩
  · exact hM.plain r hr _ ⟨_, _, _, rfl⟩ fun o' h' e => by have := sr_inj e; omega
  · exact hM.plain r hr _ ⟨_, _, _, rfl⟩ fun o' h' e => by simp [sr] at e
  · obtain ⟨_, _, rfl⟩ := wv_mem.1 hl
    exact hM.plain R hR _ ⟨_, _, _, rfl⟩ fun o' h' e => by simp only [sr, Loc.byte.injEq] at e; exact nmC_ne e.1
theorem o6_own {r : Nat} (hr : r < 8) : OwnO k (blk h hρ r) (O6 k d h hρ r) where
  own := fun o ho _ => .inl ⟨o, ho, rfl⟩
  given := fun l hl => by obtain ⟨_, _, _, _, _, rfl⟩ := o6_shr h hρ hr hl; exact not_given h (ρ := ρ) (.inl ⟨_, _, _, rfl⟩)

/-- **The frame**: each block goes its phases, and `next` gets the memories put together. -/
theorem own_row {L N B n : Nat} {M : Mem} {Ts : Nat → Nat → Tree} {G : Nat → Nat → Option (List Nat)} (Fn : Nat → Mem → (Nat → Tree) → Prop) (hM : Grp k d h hρ L M)
    (hst : ∀ r < 8, ∀ q < 1024, Stay (eb h hρ r q) (mem0 k d) (Given k) (fun l => Shr (blk h hρ r) l ∨ Y6 k d h hρ r l) (G (q / 32)) [] (Ts r q))
    (run : ∀ r < 8, Cta (eb h hρ r) (mem0 k d) (Given k) (Rd6 k d h hρ r) (O6 k d h hρ r) (Dl k (blk h hρ r)) false B (fun M' T' => (∀ l, O6 k d h hρ r l → (M' l).plain) ∧ Fn r M' T') N 0 M (Ts r))
    (arr : ∀ r < 8, ∀ M' T', Fn r M' T' → ∃ s, ∀ q < 1024, ∃ K K', T' q = .act (.arr s) K ∧ K [] = .act (.await (s + 1)) K')
    (next : ∀ (Ms : Nat → Mem) (Ts' : Nat → Nat → Tree) (M' : Mem), (∀ r < 8, Fn r (Ms r) (Ts' r)) → (∀ r < 8, ∀ l, O6 k d h hρ r l → (M' l).plain ∧ M' l = Ms r l) → (∀ l, (∀ r < 8, ¬O6 k d h hρ r l) → (M l).plain → M' l = M l) →
      ∀ Ts'' : Nat → Nat → Tree, (∀ r < 8, ∀ q < 1024, Ts'' r q = ((Ts' r q).next []).next []) → Row h hρ N B false n M' Ts'') :
    Row h hρ N B false (n + 1) M Ts := by
  have hap : ∀ r < 8, ∀ r' < 8, r' ≠ r → ∀ l, O6 k d h hρ r l → ¬O6 k d h hρ r' l := fun r hr r' hr' hne l h1 h2 => o6_apart h hρ hr hr' hne l h1 h2
  refine ⟨fun r l => Shr (blk h hρ r) l ∨ Y6 k d h hρ r l, O6 k d h hρ, fun _ => G, fun _ _ => [], true, _, ⟨_, hst, .inl fun _ _ _ h => h⟩, .inl rfl, run, hap, fun Ms Ts' hF => ?_⟩
  obtain ⟨M', k1, k2, k3⟩ := glue (O := O6 k d h hρ) hap Ms M
  refine .inr ⟨fun _ => rfl, fun r hr => arr r hr _ _ (hF r hr).2, M', k1, next Ms Ts' M' (fun r hr => (hF r hr).2) (fun r hr l hl => ?_) k3⟩
  have hp := (hF r hr).1 l hl
  have e := k2 r hr l hl hp
  exact ⟨by rw [e]; exact hp, e⟩

/-- The group after such a step, where the staged scores stand. -/
theorem Grp.own {L : Nat} {M M' : Mem} {Ms : Nat → Mem} (hL : L ≤ 2 ^ 19) (hM : Grp k d h hρ L M) (hS : ∀ r < 8, ∀ p < 8 * ((ln L r + 7) / 8), ∀ j < 2, Ms r (sr (blk h hρ r) (17024 + 2 * p + j)) = .num (val k d ρ L (st L r + p) / 256 ^ j % 256))
    (h1 : ∀ r < 8, ∀ l, O6 k d h hρ r l → (M' l).plain ∧ M' l = Ms r l) (h2 : ∀ l, (∀ r < 8, ¬O6 k d h hρ r l) → (M l).plain → M' l = M l) : Grp k d h hρ L M' := by
  have hpl {l : Loc} (hl : (M l).plain) : (M' l).plain := by
    by_cases hx : ∃ r < 8, O6 k d h hρ r l
    · obtain ⟨r, hr, hx⟩ := hx; exact (h1 r hr l hx).1
    · rw [h2 l (fun r hr h => hx ⟨r, hr, h⟩) hl]; exact hl
  refine ⟨fun l hl => ?_, fun R hR l hl ho => hpl (hM.plain R hR l hl ho), fun R hR p hp j hj => ?_, fun l hl => hpl (hM.mine l hl)⟩
  · have hb := mem0_plain h hl
    rw [h2 l (fun r hr hx => (o6_own h hρ hr).given l hx hl) (by rw [hM.given l hl]; exact hb), hM.given l hl]
  · have := ln_le (L := L) (r := R) hL
    rw [(h1 R hR _ (.inl ⟨_, by omega, rfl⟩)).2]; exact hS R hR p hp j hj
end
end Lachesis.TopK
#print axioms Lachesis.TopK.own_row
#print axioms Lachesis.TopK.Grp.own
