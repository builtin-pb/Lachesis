import Kernels.TopK.S1
import Kernels.TopK.F2

/-! # The third step: what its ways share, and the scatter's way; and a long row from there to its end -/

namespace Lachesis.TopK
open Front
variable {k : KLaunch} {d : KDecoded}
variable [Behind]

section
variable (h : Setup k d) {ρ : Nat} (hρ : ρ < rows k)

/-- What block `r` may store whatever its threads are told; and what it may load where the others store within `X`. -/
def X03 (k : KLaunch) (d : KDecoded) (h : Setup k d) {ρ : Nat} (hρ : ρ < rows k) (r : Nat) (l : Loc) : Prop := Shr (blk h hρ r) l ∨ Y3 k d h hρ r l
def RdX (k : KLaunch) (d : KDecoded) (h : Setup k d) {ρ : Nat} (hρ : ρ < rows k) (X : Nat → Loc → Prop) (r : Nat) (l : Loc) : Prop := ¬Aw k ρ l ∧ (∀ r' < 8, r' ≠ r → ¬X r' l) ∧ (true = true ∨ Home (blk h hρ r) l)
include h hρ

omit [Behind] in
theorem own_x03 {r : Nat} (hr : r < 8) : OwnR (blk h hρ r) (RdX k d h hρ (X03 k d h hρ) r) := fun o ho => by
  have sg {R o' : Nat} (hR : 148352 ≤ o' ∧ o' + 4 ≤ 148416) (h2 : sr (blk h hρ r) o ∈ wd (blk h hρ R) o') : False := by
    obtain ⟨j, hj, e⟩ := wd_mem.1 h2; simp only [sr, Loc.byte.injEq] at e; have := e.2.2; omega
  refine ⟨fun ⟨i, _, hm⟩ => ?_, fun r' hr' hne hl' => ?_, .inl rfl⟩
  · obtain ⟨_, _, e⟩ := mine_heap h hm; cases e
  · rcases hl' with ⟨v', u', o', e⟩ | ⟨R, hR, h2 | h2 | h2⟩
    · simp only [sr, Loc.byte.injEq, Option.some.injEq, Prod.mk.injEq] at e; exact hne (blk_inj h hρ hr' hr e.2.1.1.symm)
    · obtain ⟨_, _, e⟩ := wv_mem.1 h2; simp only [sr, Loc.byte.injEq] at e; exact nmC_ne e.1.symm
    · exact sg (by omega) h2
    · exact sg (by omega) h2

/-- **The third step up to the finder**, for any way that a block goes on from there: `O r` holds of what block `r` writes, `X r` of what the others need to know it may; `Fn r` is what it comes to at the cluster's barrier, and `next` puts the blocks' memories together. Where the wide claim is too much for what the others load, the phases are followed to a cut. -/
theorem step3 {F L N B n b0 : Nat} {M : Mem} {Ts : Nat → Nat → Tree} {O X : Nat → Loc → Prop} (hL2 : 16384 < L ∧ L ≤ 2 ^ 19) (hb0 : b0 < 1024) (hbin : IsBin3 k d ρ L b0) (hM : Grp k d h hρ L M) (hh : ∀ R < 8, ∀ b < 1024, Holds4 M (blk h hρ R) (528 + 4 * b) (tot k d ρ L b))
    (hT : ∀ r < 8, ∀ q < 1024, Ts r q = ((T2123 (t := tb h hρ r q) F L (st L r) (ln L r) (sg L r)).next []).next [])
    (hO : ∀ r < 8, OwnO k (blk h hρ r) (O r)) (hOp : ∀ r < 8, ∀ l, O r l → (M l).plain) (hap : ∀ r < 8, ∀ r' < 8, r' ≠ r → ∀ l, O r l → ¬O r' l) (hrX : ∀ r < 8, OwnR (blk h hρ r) (RdX k d h hρ X r))
    (hX : (∀ r < 8, ∀ l, X03 k d h hρ r l → X r l) ∨ ∀ r < 8, (∀ l, O r l → X r l) ∧ ∀ M Ts, (∀ l, O r l → (M l).plain) → Fd3 k d h hρ L r b0 M → (∀ q < 1024, Ts q = (T2172 (t := tb h hρ r q) F L (st L r) (ln L r) (sg L r)).next []) →
      Cut (eb h hρ r) (mem0 k d) (Given k) (RdX k d h hρ (X03 k d h hρ) r) (O r) (Dl k (blk h hρ r)) false (B + 9) (X r) N 2 M Ts) (Fn : Nat → Mem → (Nat → Tree) → Prop)
    (rest : ∀ r < 8, ∀ M Ts, (∀ l, O r l → (M l).plain) → Fd3 k d h hρ L r b0 M → (∀ q < 1024, Ts q = (T2172 (t := tb h hρ r q) F L (st L r) (ln L r) (sg L r)).next []) →
      Cta (eb h hρ r) (mem0 k d) (Given k) (RdX k d h hρ X r) (O r) (Dl k (blk h hρ r)) false (B + 9) (Fn r) N 2 M Ts)
    (next : ∀ (Ms : Nat → Mem) (Ts' : Nat → Nat → Tree), (∀ r < 8, Fn r (Ms r) (Ts' r)) → (∀ r < 8, ∃ s, ∀ q < 1024, ∃ K K', Ts' r q = .act (.arr s) K ∧ K [] = .act (.await (s + 1)) K') ∧
      ∀ M', (∀ r < 8, ∀ l, O r l → (Ms r l).plain → M' l = Ms r l) → (∀ l, (∀ r < 8, ¬O r l) → (M l).plain → M' l = M l) → ∀ Ts'' : Nat → Nat → Tree, (∀ r < 8, ∀ q < 1024, Ts'' r q = ((Ts' r q).next []).next []) → Row h hρ (N + 2) (B + 9) false n M' Ts'') :
    Row h hρ (N + 2) (B + 9) false (n + 1) M Ts := by
  have hS (r : Nat) (hr : r < 8) : S3 k d h hρ L r M := by
    refine ⟨hM.given, fun l hl => ?_, hM.score r hr⟩
    rcases hl with ⟨o, ho, rfl⟩ | ⟨v, u, o, rfl⟩ | ⟨R, hR, hl⟩
    · exact hM.plain r hr _ ⟨_, _, _, rfl⟩ fun o' h' e => by have := sr_inj e; omega
    · exact hM.plain r hr _ ⟨_, _, _, rfl⟩ fun o' h' e => by simp [sr] at e
    · obtain ⟨_, _, rfl⟩ := wv_mem.1 hl
      exact hM.plain R hR _ ⟨_, _, _, rfl⟩ fun o' h' e => by simp only [sr, Loc.byte.injEq] at e; exact nmC_ne e.1
  refine ⟨X, O, fun _ => G3, fun _ _ => [], true, Fn, ?_⟩
  constructor
  · refine ⟨X03 k d h hρ, fun r hr q hq => by rw [hT r hr q hq]; exact stay3 h hρ hr hq _ _, hX.imp id fun hX r hr => ⟨(hX r hr).1, ?_⟩⟩
    exact .inr (pre3p h hρ (own_x03 h hρ hr) (hO r hr) (B := B) hr hL2 (hS r hr) (hh r hr) (hOp r hr) (hT r hr) fun M1 T1 hp1 hM1 hw1 hT1 =>
      .inr (fnd3p h hρ (own_x03 h hρ hr) (hO r hr) (B := B) hr hL2 hb0 hbin hM1 hw1 hp1 hT1 fun M2 T2 hp2 hM2 hT2 => (hX r hr).2 M2 T2 hp2 hM2 hT2))
  · exact .inl rfl
  · intro r hr
    exact .inr (pre3p h hρ (hrX r hr) (hO r hr) (B := B) hr hL2 (hS r hr) (hh r hr) (hOp r hr) (hT r hr) fun M1 T1 hp1 hM1 hw1 hT1 =>
      .inr (fnd3p h hρ (hrX r hr) (hO r hr) (B := B) hr hL2 hb0 hbin hM1 hw1 hp1 hT1 fun M2 T2 hp2 hM2 hT2 => rest r hr M2 T2 hp2 hM2 hT2))
  · exact hap
  · intro Ms Ts' hF
    obtain ⟨n1, n2⟩ := next Ms Ts' hF
    obtain ⟨M', k1, k2, k3⟩ := glue (O := O) hap Ms M
    exact .inr ⟨fun _ => rfl, n1, M', k1, n2 M' k2 k3⟩

/-- What all of the third step's ways leave as it was: the input, the row's own global memory, the staged scores. -/
theorem grp3 {L : Nat} {M M' : Mem} {Ms : Nat → Mem} {O : Nat → Loc → Prop} (hL : L ≤ 2 ^ 19) (hM : Grp k d h hρ L M) (hO : ∀ r < 8, OwnO k (blk h hρ r) (O r)) (hS : ∀ r < 8, ∀ p < 8 * ((ln L r + 7) / 8), ∀ j < 2, Ms r (sr (blk h hρ r) (17024 + 2 * p + j)) = .num (val k d ρ L (st L r + p) / 256 ^ j % 256)) (hpl : ∀ r < 8, ∀ l, O r l → (Ms r l).plain)
    (h1 : ∀ r < 8, ∀ l, O r l → (Ms r l).plain → M' l = Ms r l) (h2 : ∀ l, (∀ r < 8, ¬O r l) → (M l).plain → M' l = M l) : Grp k d h hρ L M' := by
  have hpl {l : Loc} (hl : (M l).plain) : (M' l).plain := by
    by_cases hx : ∃ r < 8, O r l
    · obtain ⟨r, hr, hx⟩ := hx
      have := hpl r hr l hx
      rw [h1 r hr l hx this]; exact this
    · rw [h2 l (fun r hr h => hx ⟨r, hr, h⟩) hl]; exact hl
  refine ⟨fun l hl => ?_, fun R hR l hl ho => hpl (hM.plain R hR l hl ho), fun R hR p hp j hj => ?_, fun l hl => hpl (hM.mine l hl)⟩
  · have hb := mem0_plain h hl
    rw [h2 l (fun r hr hx => (hO r hr).given l hx hl) (by rw [hM.given l hl]; exact hb), hM.given l hl]
  · have e := hS R hR p hp j hj
    have := ln_le (L := L) (r := R) hL
    rw [h1 R hR _ ((hO R hR).own _ (by omega) (by omega)) (by rw [e]; trivial)]; exact e

/-- **The scatter's way**: where the bin at the margin holds no more than 2,048. -/
theorem step3a {F L N B n b0 : Nat} {M : Mem} {Ts : Nat → Nat → Tree} (hF : 4 ≤ F) (hL2 : 16384 < L ∧ L ≤ 2 ^ 19) (hb0 : b0 < 1024) (hbin : IsBin3 k d ρ L b0) (htot : tot k d ρ L b0 ≤ 2048) (hM : Grp k d h hρ L M) (hh : ∀ R < 8, ∀ b < 1024, Holds4 M (blk h hρ R) (528 + 4 * b) (tot k d ρ L b))
    (hT : ∀ r < 8, ∀ q < 1024, Ts r q = ((T2123 (t := tb h hρ r q) F L (st L r) (ln L r) (sg L r)).next []).next [])
    (next : ∀ M Ts, Grp k d h hρ L M → (∀ r < 8, Sc3 k d h hρ L r b0 M) → (∀ r < 8, ∀ j < 8, HoldsV M (blk h hρ r) nmC (4 * j) (pk k d ρ L b0 j)) →
      (∀ r < 8, ∀ q < 1024, Ts r q = ((T2699 (t := tb h hρ r q) F (st L r) (na4 k d ρ L b0 r) (ne4 k d ρ L b0 r) (te4 k d ρ L b0 r)).next []).next []) → Row h hρ (N + 4) (B + 328) false n M Ts) :
    Row h hρ (N + 4) (B + 328) false (n + 1) M Ts := by
  have hap : ∀ r < 8, ∀ r' < 8, r' ≠ r → ∀ l, X3 k d h hρ r l → ¬X3 k d h hρ r' l := fun r hr r' hr' hne l h1 h2 => x3_apart h hρ hr hr' hne l h1 h2
  have hOp (r : Nat) (hr : r < 8) (l : Loc) (hl : X3 k d h hρ r l) : (M l).plain := by
    rcases hl with ⟨o, ho, rfl⟩ | ⟨v, u, o, rfl⟩ | ⟨R, hR, hl⟩
    · exact hM.plain r hr _ ⟨_, _, _, rfl⟩ fun o' h' e => by have := sr_inj e; omega
    · exact hM.plain r hr _ ⟨_, _, _, rfl⟩ fun o' h' e => by simp [sr] at e
    · obtain ⟨_, _, rfl⟩ := wv_mem.1 hl
      exact hM.plain R hR _ ⟨_, _, _, rfl⟩ fun o' h' e => by simp only [sr, Loc.byte.injEq] at e; exact nmC_ne e.1
  refine step3 h hρ (N := N + 2) (B := B + 319) (O := X3 k d h hρ) (X := X03 k d h hρ) hL2 hb0 hbin hM hh hT (fun r _ => x3_own h hρ) hOp hap (fun r hr => own_x03 h hρ hr) (.inl fun _ _ _ h => h)
    (fun r M' T' => Sc3 k d h hρ L r b0 M' ∧ (∀ R < 8, HoldsV M' (blk h hρ R) nmC (4 * r) (pk k d ρ L b0 r)) ∧ ∀ q < 1024, T' q = T2699 (t := tb h hρ r q) F (st L r) (na4 k d ρ L b0 r) (ne4 k d ρ L b0 r) (te4 k d ρ L b0 r))
    (fun r hr M1 T1 _ hM1 hT1 => ?_) fun Ms Ts' hFn => ⟨fun r hr => ⟨9500, fun q hq => by rw [(hFn r hr).2.2 q hq]; exact T2699_arr⟩, fun M' h1 h2 Ts'' hT'' => ?_⟩
  · exact .inr (scat3p h hρ (own_x03 h hρ hr) (B := B) hF hr hL2 hb0 hbin hM1 htot hT1 fun M2 T2 hM2 hT2 => snd3r h hρ (B := B + 322) (n := N) (own_x03 h hρ hr) hr hL2 hb0 hbin hM2 hT2 fun M3 T3 hM3 hC3 hT3 => ⟨hM3, hC3, hT3⟩)
  · have hG := grp3 h hρ hL2.2 hM (fun r _ => x3_own h hρ) (fun r hr => (hFn r hr).1.score) (fun r hr => (hFn r hr).1.plain) h1 h2
    have own {r o v : Nat} (hr : r < 8) (ho : 32 ≤ o) (hv : Holds4 (Ms r) (blk h hρ r) o v) : Holds4 M' (blk h hρ r) o v := hv.eq_of fun l hl hp => h1 r hr l (wd_x3 h hρ ho hl) hp
    refine next M' Ts'' hG (fun r hr => ?_) (fun r hr j hj i hi => ?_) fun r hr q hq => by rw [hT'' r hr q hq, (hFn r hr).2.2 q hq]
    · have hS := (hFn r hr).1
      refine ⟨⟨hG.given, fun l hl => ?_, hG.score r hr⟩, own hr (by omega) hS.na, own hr (by omega) hS.ne, ?_, ?_⟩
      · have := hS.plain l hl; rw [h1 r hr l hl this]; exact this
      · obtain ⟨I, a1, a2⟩ := hS.chosen; exact ⟨I, fun y hy => let ⟨a, b, c⟩ := a1 y hy; ⟨a, b, own hr (by omega) c⟩, a2⟩
      · obtain ⟨J, a1, a2⟩ := hS.tied; exact ⟨J, fun y hy => let ⟨a, b, c, e⟩ := a1 y hy; ⟨a, b, own hr (by omega) c, own hr (by omega) e⟩, a2⟩
    · have e := (hFn j hj).2.1 r hr i hi
      rw [h1 j hj _ (.inr (.inr ⟨r, hr, wv_mem.2 ⟨i, hi, rfl⟩⟩)) (by rw [e]; trivial)]; exact e

/-- **A long row from its third step to its end**, where the bin at the margin holds no more than 2,048 of its scores. -/
theorem row_scat {F L N B n b0 : Nat} {M : Mem} {Ts : Nat → Nat → Tree} (hF : 6 ≤ F) (hL2 : 16384 < L ∧ L ≤ 2 ^ 19) (hL3 : L = len k ρ) (hb0 : b0 < 1024) (hbin : IsBin3 k d ρ L b0) (htot : tot k d ρ L b0 ≤ 2048) (hM : Grp k d h hρ L M) (hh : ∀ R < 8, ∀ b < 1024, Holds4 M (blk h hρ R) (528 + 4 * b) (tot k d ρ L b))
    (hT : ∀ r < 8, ∀ q < 1024, Ts r q = ((T2123 (t := tb h hρ r q) F L (st L r) (ln L r) (sg L r)).next []).next []) : Row h hρ (N + 36) (B + 328) false (n + 3) M Ts :=
  step3a h hρ (N := N + 32) (n := n + 2) (by omega) hL2 hb0 hbin htot hM hh hT fun M1 T1 hM1 hS hC hT1 =>
    step4 h hρ (N := N + 34) (B := B + 286) (n := n + 1) (by omega) hL2 hL3 hb0 hbin htot hM1 hS hC hT1 fun M2 T2 hM2 hT2 =>
      step5 h hρ (N := N + 4) (B := B + 282) (n := n) hF hL2 hL3 hb0 hbin htot hM2 hT2
end
end Lachesis.TopK
#print axioms Lachesis.TopK.row_scat
