import Kernels.TopK.E7

/-! # A long row's copies are issued once, in the block's second phase, each to its own place -/

namespace Lachesis.TopK
open Front
variable {k : KLaunch} {d : KDecoded}

section
variable (h : Setup k d) {ρ : Nat} (hρ : ρ < rows k) {r q : Nat}
include h hρ

theorem Once.stgs {L : Nat} {X T : Tree} (hr : r < 8) (hL : L = length k ρ) (hL3 : L = len k ρ) (hL2 : 16384 < L ∧ L ≤ 2 ^ 19) (hX : Once (eb h hρ r q) (mem0 k d) (Given k) (Dl k (blk h hρ r)) 1 0 X) {i b : Nat} (hS : Stgs h hρ r q L X i b T) :
    Once (eb h hρ r q) (mem0 k d) (Given k) (Dl k (blk h hρ r)) 1 0 T := by
  induction hS with
  | done => exact hX
  | tau _ ih => exact ih
  | @stage i b T hi _ ih =>
    refine ⟨fun _ => ⟨rfl, rfl, (stg_into h hρ (q := q) hr hL3 hL2 hi fun e he l hl => ?_).1⟩, fun _ _ => Once.act' rfl fun _ _ => ih⟩
    unfold Dl
    rw [blk_row h hρ r, blk_rk h hρ hr, ← hL]
    refine ⟨by rw [toInt_small (by omega)]; omega, i, hi, ?_⟩
    rcases lgS_mem.1 he with rfl | rfl
    · exact (List.mem_append.1 hl).symm
    · exact .inl hl

attribute [local irreducible] tS in
set_option maxRecDepth 100000 in
theorem once_long {F L : Nat} (hF : 4 ≤ F) (hr : r < 8) (hq : q < 1024) (hL : L = length k ρ) (hL3 : L = len k ρ) (hL2 : 16384 < L ∧ L ≤ 2 ^ 19) : Once (eb h hρ r q) (mem0 k d) (Given k) (Dl k (blk h hρ r)) 0 0 (T0 (k := k) (t := tb h hρ r q) F) := by
  have hrw : rw_ k (tb h hρ r q).1 = ρ := blk_row h hρ r
  obtain ⟨b, -, hS⟩ := stgs h hρ (q := q) hF hr hL3 hL2
  have p1 : Once (eb h hρ r q) (mem0 k d) (Given k) (Dl k (blk h hρ r)) 0 0 (T1698 (t := tb h hρ r q) F L (L + 7) (vL L) L) := by
    refine Once.act' rfl fun as ha => ?_
    obtain rfl : as = [] := List.eq_nil_of_length_eq_zero ha.1
    change Once _ _ _ _ 1 0 ((T1698 (t := tb h hρ r q) F L (L + 7) (vL L) L).next [])
    rw [T1698_next h hρ hr hq hL3 hL2]
    exact Once.act' rfl fun _ _ => Once.act' rfl fun _ _ => Once.br' (fun _ => Once.act' rfl fun _ _ => Once.act' rfl fun _ _ => Once.stgs h hρ hr hL hL3 hL2 (ca1804 _ _ _ _ _ _ _ _ _ _) hS) fun _ => ca1804 _ _ _ _ _ _ _ _ _ _
  obtain ⟨K, h1, h2⟩ := long0 h hρ (F := F) hr hq hL hL2
  rw [h1]
  refine Once.act' rfl fun as ha => ?_
  rw [told_len h _ ha, hrw, ← hL, h2]
  exact Once.br' (fun hc => Once.act' rfl fun _ _ => p1) fun _ => p1
end
end Lachesis.TopK
#print axioms Lachesis.TopK.once_long
