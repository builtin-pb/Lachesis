import Kernels.TopK.S3
import Kernels.TopK.H7

/-! # The third step where the margin's bin holds more than 2,048 and is probed: its sub-bins are counted -/

namespace Lachesis.TopK
open Front
noncomputable section
variable {k : KLaunch} {d : KDecoded}
variable [Behind]

/-- How many of the row are above the bin at the margin. -/
noncomputable abbrev abv3 (k : KLaunch) (d : KDecoded) (ρ L b0 : Nat) : Nat := L - cs3 k d ρ L (b0 + 1)

section
variable (h : Setup k d) {ρ : Nat} (hρ : ρ < rows k)
include h hρ

theorem x3_plain {L r : Nat} {M : Mem} (hM : Grp k d h hρ L M) (hr : r < 8) (l : Loc) (hl : X3 k d h hρ r l) : (M l).plain := by
  rcases hl with ⟨o, ho, rfl⟩ | ⟨v, u, o, rfl⟩ | ⟨R, hR, hl⟩
  · exact hM.plain r hr _ ⟨_, _, _, rfl⟩ fun o' h' e => by have := sr_inj e; omega
  · exact hM.plain r hr _ ⟨_, _, _, rfl⟩ fun o' h' e => by simp [sr] at e
  · obtain ⟨_, _, rfl⟩ := wv_mem.1 hl
    exact hM.plain R hR _ ⟨_, _, _, rfl⟩ fun o' h' e => by simp only [sr, Loc.byte.injEq] at e; exact nmC_ne e.1

/-- **PROBE1's way**: each block has its scores of the bin counted by 2,048 sub-bins. -/
theorem step3b {F L N B n b0 : Nat} {M : Mem} {Ts : Nat → Nat → Tree} (hF : 5 ≤ F) (hL3 : L = len k ρ) (hL2 : 16384 < L ∧ L ≤ 2 ^ 19) (hb0 : b0 < 1024) (hbin : IsBin3 k d ρ L b0) (htot : 2048 < tot k d ρ L b0) (hp : probed b0) (hM : Grp k d h hρ L M)
    (hh : ∀ R < 8, ∀ b < 1024, Holds4 M (blk h hρ R) (528 + 4 * b) (tot k d ρ L b)) (hT : ∀ r < 8, ∀ q < 1024, Ts r q = ((T2123 (t := tb h hρ r q) F L (st L r) (ln L r) (sg L r)).next []).next [])
    (next : ∀ M Ts, Grp k d h hρ L M → (∀ R < 8, ∀ t < 2048, Holds4 M (blk h hρ R) (148096 + 4 * t) (num (ln L R) fun p => kb k d ρ L R p = b0 ∧ sb1 k d ρ L R b0 p = t)) →
      (∀ r < 8, ∀ q < 1024, Ts r q = (((T11372 (t := tb h hρ r q) F L (st L r) (ln L r) b0 (2048 - abv3 k d ρ L b0) (sg L r) (bs b0)).next []).next []).next []) → Row h hρ (N + 4) (B + 328) false n M Ts) :
    Row h hρ (N + 4) (B + 328) false (n + 1) M Ts := by
  have hap : ∀ r < 8, ∀ r' < 8, r' ≠ r → ∀ l, X3 k d h hρ r l → ¬X3 k d h hρ r' l := fun r hr r' hr' hne l h1 h2 => x3_apart h hρ hr hr' hne l h1 h2
  have hOz : ∀ {r o : Nat}, tb3 b0 ≤ o → o < tb3 b0 + 8192 → X3 k d h hρ r (sr (blk h hρ r) o) := fun {r o} h1 _ => .inl ⟨o, by unfold tb3 at h1; split at h1 <;> omega, rfl⟩
  let Te (r q : Nat) : Tree := T11372 (t := tb h hρ r q) F L (st L r) (ln L r) b0 (2048 - abv3 k d ρ L b0) (sg L r) (bs b0)
  have hTe (r q : Nat) : ∃ K K', (Te r q).next [] = .act (.arr 4429) K ∧ K [] = .act (.await 4430) K' := ⟨_, _, rfl, rfl⟩
  refine step3 h hρ (N := N + 2) (B := B + 319) (O := X3 k d h hρ) (X := Xn3 k d h hρ) hL2 hb0 hbin hM hh hT (fun r _ => x3_own h hρ) (fun r hr => x3_plain h hρ hM hr) hap (fun r hr o _ => own_xn3 h hρ hr o)
    (.inr fun r hr => ⟨fun _ => .inr, fun M1 T1 _ hM1 hT1 => cut_probe h hρ (B := B + 313) (n := N + 1) (by omega) hr hL3 hL2 hb0 hbin hM1 htot hp hT1⟩)
    (fun r M' T' => Pc3 k d h hρ L r b0 M' ∧ ∀ q < 1024, T' q = (Te r q).next [])
    (fun r hr M1 T1 _ hM1 hT1 => ?_) fun Ms Ts' hFn => ⟨fun r hr => ⟨4429, fun q hq => by rw [(hFn r hr).2 q hq]; exact hTe r q⟩, fun M' h1 h2 Ts'' hT'' => ?_⟩
  · exact .inr (rec3p h hρ (fun o _ => own_xn3 h hρ hr o) (x3_own h hρ) (B := B + 313) (by omega) hr hL3 hL2 hb0 hbin hM1 htot hM1.plain (fun _ => hOz) hT1
      (fun _ M2 T2 _ hM2 hT2 => prb1 h hρ (own_xn3 h hρ hr) (B := B) (n := N) hF hr hL2 hb0 hp hM2 hT2 fun M3 T3 hM3 hT3 => by
        have hH : Halt T3 ∧ Pc3 k d h hρ L r b0 M3 ∧ ∀ q < 1024, T3 q = (Te r q).next [] := ⟨.inr ⟨4429, fun q hq => by rw [hT3 q hq]; exact hTe r q⟩, hM3, hT3⟩
        cases N
        · exact hH
        · exact .inl hH) fun hn => absurd hp hn)
  · have hG := grp3 h hρ hL2.2 hM (fun r _ => x3_own h hρ) (fun r hr => (hFn r hr).1.score) (fun r hr => (hFn r hr).1.plain) h1 h2
    exact next M' Ts'' hG (fun R hR t ht => ((hFn R hR).1.hist t ht).eq_of fun l hl hp => h1 R hR l (wd_x3 h hρ (by omega) hl) hp) fun r hr q hq => by rw [hT'' r hr q hq, (hFn r hr).2 q hq]
end
end
end Lachesis.TopK
#print axioms Lachesis.TopK.step3b
