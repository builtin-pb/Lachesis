import Kernels.TopK.S2

/-! # The third step where the bin is probed: a cut after its first phases

Here the blocks count sub-bins at words where, for all that can be told beforehand, others might send their least and greatest keys. When every block has found that its bin is probed, no thread sends anything more in the step. -/

namespace Lachesis.TopK
open Front
variable {k : KLaunch} {d : KDecoded}
variable [Behind]

omit [Behind] in
theorem cut_here {e : Nat → Env Reg Loc} {M0 : Mem} {Inp rd O D X : Loc → Prop} {first : Bool} {B : Nat} {G : Nat → Nat → Option (List Nat)} {L : Nat → List Nat} {M : Mem} {Ts : Nat → Tree} (h : ∀ t < 1024, Stay (e t) M0 Inp X (G (t / 32)) (L (t / 32)) (Ts t)) :
    ∀ {n b : Nat}, Cut e M0 Inp rd O D first B X n b M Ts
  | 0, _ => ⟨G, L, h⟩
  | _ + 1, _ => .inl ⟨G, L, h⟩

section
variable (h : Setup k d) {ρ : Nat} (hρ : ρ < rows k) {r : Nat}

/-- What block `r` may store, its own memory and its count in the others'. -/
def Xn3 (k : KLaunch) (d : KDecoded) (h : Setup k d) {ρ : Nat} (hρ : ρ < rows k) (r : Nat) (l : Loc) : Prop := Shr (blk h hρ r) l ∨ X3 k d h hρ r l
include h hρ

omit [Behind] in
theorem own_xn3 (hr : r < 8) (o : Nat) : RdX k d h hρ (Xn3 k d h hρ) r (sr (blk h hρ r) o) := by
  refine ⟨fun ⟨i, _, hm⟩ => ?_, fun r' hr' hne hl' => ?_, .inl rfl⟩
  · obtain ⟨_, _, e⟩ := mine_heap h hm; cases e
  · rcases hl' with ⟨v', u', o', e⟩ | hx
    · simp only [sr, Loc.byte.injEq, Option.some.injEq, Prod.mk.injEq] at e; exact hne (blk_inj h hρ hr' hr e.2.1.1.symm)
    · rcases hx with ⟨o', _, e⟩ | ⟨v', u', o', e⟩ | ⟨R', hR', h2⟩
      · simp only [sr, Loc.byte.injEq, Option.some.injEq, Prod.mk.injEq] at e; exact hne (blk_inj h hρ hr' hr e.2.1.1.symm)
      · simp [sr] at e
      · obtain ⟨_, _, e⟩ := wv_mem.1 h2; simp only [sr, Loc.byte.injEq] at e; exact nmC_ne e.1.symm

omit [Behind] in
/-- PROBE1 from its count on, whatever its threads are told: in the block's own memory. -/
theorem prB_mild {q F L s n b0 rm bz g : Nat} (hq : q < 1024) (M0 : Mem) (Inp : Loc → Prop) : Stay (eb h hρ r q) M0 Inp (Xn3 k d h hρ r) (G3 (q / 32)) [] (prB (t := tb h hρ r q) F L s n b0 rm bz g) := by
  have hqv : (tb h hρ r q).2.val = q := th_val h hq
  have : Mild d (tb h hρ r q) (X3 k d h hρ r) (prB (t := tb h hρ r q) F L s n b0 rm bz g) := by
    unfold prB
    exact Mild.br' (md10934 h F F _ _ _ _ _ _ _ _) (md11372 h F _ _ _ _ _ _ _)
  have := this M0 Inp
  rwa [hqv] at this

/-- **The cut**, for `step3`'s narrower claim. -/
theorem cut_probe {F L B n b b0 : Nat} {M : Mem} {Ts : Nat → Tree} (hF : 2 ≤ F) (hr : r < 8) (hL3 : L = len k ρ) (hL2 : 16384 < L ∧ L ≤ 2 ^ 19) (hb0 : b0 < 1024) (hbin : IsBin3 k d ρ L b0) (hM : Fd3 k d h hρ L r b0 M) (htot : 2048 < tot k d ρ L b0) (hp : probed b0)
    (hT : ∀ q < 1024, Ts q = (T2172 (t := tb h hρ r q) F L (st L r) (ln L r) (sg L r)).next []) :
    Cut (eb h hρ r) (mem0 k d) (Given k) (RdX k d h hρ (X03 k d h hρ) r) (X3 k d h hρ r) (Dl k (blk h hρ r)) false (B + 15) (Xn3 k d h hρ r) (n + 1) b M Ts :=
  .inr (rec3p h hρ (own_x03 h hρ hr) (x3_own h hρ) hF hr hL3 hL2 hb0 hbin hM htot hM.plain (fun o h1 _ => .inl ⟨o, by unfold tb3 at h1; split at h1 <;> omega, rfl⟩) hT
    (fun _ M1 T1 _ _ hT1 => cut_here (G := G3) (L := fun _ => []) fun q hq => by obtain ⟨y, _, e⟩ := hT1 q hq; rw [e]; exact prB_mild h hρ hq _ _) fun hn => absurd hp hn)
end
end Lachesis.TopK
#print axioms Lachesis.TopK.cut_probe
