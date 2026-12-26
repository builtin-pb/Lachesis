import Kernels.TopK.E7

/-! # A long row's copies are issued once, in the block's second phase, each to its own place -/

namespace Lachesis.TopK
open Front
variable {k : KLaunch} {d : KDecoded}

section
variable (h : Setup k d) {ρ : Nat} (hρ : ρ < rows k) {r q : Nat}
include h hρ

theorem Once.tl {D : Loc → Prop} {b c' : Nat} {z g b' m : Nat} {X : Tree} (hX : Once (eb h hρ r q) (mem0 k d) (Given k) D b c' X) : ∀ (n' j v : Nat), Once (eb h hρ r q) (mem0 k d) (Given k) D b c' (tlT z g b' m X n' j v)
  | 0, _, _ => Once.act' rfl fun _ _ => hX
  | n' + 1, j, _ => Once.act' rfl fun _ _ => Once.br' (fun _ => Once.act' rfl fun _ _ => Once.tl hX n' (j + 1) _) fun _ => Once.tl hX n' (j + 1) _

theorem Once.lp {L F : Nat} (hr : r < 8) (hL : L = length k ρ) (hL3 : L = len k ρ) (hL2 : 16384 < L ∧ L ≤ 2 ^ 19) :
    ∀ (F' i : Nat), i < sg L r → Once (eb h hρ r q) (mem0 k d) (Given k) (Dl k (blk h hρ r)) 1 0 (TopK.lp k d h hρ r q F F' L i)
  | 0, i, hi => trivial
  | F' + 1, i, hi => by
    have h4 := sg_le (r := r) hL2.2
    have hDl {l : Loc} (hl : ∃ i < sg L r, l ∈ mbp (blk h hρ r) i ∨ l ∈ dsts (blk h hρ r) L r i) : Dl k (blk h hρ r) l := by
      unfold Dl
      rw [blk_row h hρ r, blk_rk h hρ hr, ← hL]
      exact ⟨by rw [toInt_small (by omega)]; omega, hl⟩
    rw [lp_eq h hρ hr hL3 hL2 hi]
    have hX' : Once (eb h hρ r q) (mem0 k d) (Given k) (Dl k (blk h hρ r)) 1 0 (if i + 1 = sg L r then T1804 (t := tb h hρ r q) F L (st L r) (ln L r) (sg L r) else TopK.lp k d h hρ r q F F' L (i + 1)) := by
      split
      · exact ca1804 _ _ _ _ _ _ _ _ _ _
      · exact Once.lp hr hL hL3 hL2 F' (i + 1) (by omega)
    generalize (if i + 1 = sg L r then T1804 (t := tb h hρ r q) F L (st L r) (ln L r) (sg L r) else TopK.lp k d h hρ r q F F' L (i + 1)) = X at *
    have hlm : lm L r i = min (ln L r - 16384 * i) 16384 := rfl
    have hexp (tx : Nat) : Once (eb h hρ r q) (mem0 k d) (Given k) (Dl k (blk h hρ r)) 1 0 (.act (.expect (win k (tb h hρ r q) + (1280 + 8 * i)) 1 tx) fun _ => X) := Once.act' rfl fun _ _ => hX'
    have hY : Once (eb h hρ r q) (mem0 k d) (Given k) (Dl k (blk h hρ r)) 1 0 (br (ind (lm L r i / 8 = 0)) (.act (.copy (win k (tb h hρ r q) + (1280 + (17024 + 32768 * i))) (sbase k ρ + 2 * (st L r + 16384 * i)) (16 * (lm L r i / 8)) (win k (tb h hρ r q) + (1280 + 8 * i))) fun _ => .act (.expect (win k (tb h hρ r q) + (1280 + 8 * i)) 1 (16 * (lm L r i / 8))) fun _ => X) (.act (.expect (win k (tb h hρ r q) + (1280 + 8 * i)) 1 0) fun _ => X)) := by
      refine Once.br' (fun hc => ⟨fun _ => ⟨rfl, rfl, fun fp he l hl => ?_, fun fp he l hl => ?_⟩, fun _ _ => hexp _⟩) fun _ => hexp _
      · have hc := ind_eq.1 hc
        rw [Nat.mod_eq_of_lt (by omega)] at he
        rw [h.bytes_sr _ (o := 17024 + 32768 * i) rfl (by omega) rfl (by omega) (by omega)] at he
        cases he
        exact hDl ⟨i, hi, .inr hl⟩
      · have : (eb h hρ r q).mbar (.sp .shared) _ = some fp := he
        rw [mbar_at h hρ rfl (by omega)] at this
        cases this; exact hDl ⟨i, hi, .inl hl⟩
    exact Once.br' (fun _ => Once.act' rfl fun _ _ => Once.tl h hρ hY 7 0 _) fun _ => hY

set_option maxRecDepth 100000 in
theorem once_long {F L : Nat} (hr : r < 8) (hq : q < 1024) (hL : L = length k ρ) (hL3 : L = len k ρ) (hL2 : 16384 < L ∧ L ≤ 2 ^ 19) : Once (eb h hρ r q) (mem0 k d) (Given k) (Dl k (blk h hρ r)) 0 0 (T0 (k := k) (t := tb h hρ r q) F) := by
  have hrw : rw_ k (tb h hρ r q).1 = ρ := blk_row h hρ r
  have hp := (sg_pos hr hL2.1).1
  have p1 : Once (eb h hρ r q) (mem0 k d) (Given k) (Dl k (blk h hρ r)) 0 0 (T1698 (t := tb h hρ r q) F L (L + 7) (vL L) L) := by
    refine Once.act' rfl fun as ha => ?_
    obtain rfl : as = [] := List.eq_nil_of_length_eq_zero ha.1
    change Once _ _ _ _ 1 0 ((T1698 (t := tb h hρ r q) F L (L + 7) (vL L) L).next [])
    rw [T1698_next h hρ hr hq hL3 hL2]
    exact Once.act' rfl fun _ _ => Once.act' rfl fun _ _ => Once.br' (fun _ => Once.act' rfl fun _ _ => Once.act' rfl fun _ _ => Once.lp h hρ hr hL hL3 hL2 F 0 hp) fun _ => ca1804 _ _ _ _ _ _ _ _ _ _
  obtain ⟨K, h1, h2⟩ := long0 h hρ (F := F) hr hq hL hL2
  rw [h1]
  refine Once.act' rfl fun as ha => ?_
  rw [told_len h _ ha, hrw, ← hL, h2]
  exact Once.br' (fun hc => Once.act' rfl fun _ _ => p1) fun _ => p1
end
end Lachesis.TopK
#print axioms Lachesis.TopK.once_long
