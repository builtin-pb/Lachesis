import Kernels.Llama4RoutingNext.Count

/-! # How many tiles there are -/

namespace Lachesis.Llama4RoutingNext
open Front

variable {k : KLaunch}

theorem upTo_succ (n : Nat) : upTo k (n + 1) = upTo k n + tilesOf k n := by simp [upTo, List.range_succ]

theorem upTo_mono {m n : Nat} (h : m ≤ n) : upTo k m ≤ upTo k n := by
  induction n with
  | zero => obtain rfl : m = 0 := by omega
            exact le_rfl
  | succ n ih =>
    rcases h.eq_or_lt with rfl | h
    · exact le_rfl
    · rw [upTo_succ]; have := ih (by omega); omega

theorem tokens_sum (f : Nat → Nat) (N : Nat) : ∀ n, ((List.range n).map fun e => Nat.count (f · = e) N).sum + Nat.count (fun i => n ≤ f i) N = N
  | 0 => by simp
  | n + 1 => by
    have ih := tokens_sum f N n
    have : Nat.count (fun i => n ≤ f i) N = Nat.count (f · = n) N + Nat.count (fun i => n + 1 ≤ f i) N := by
      clear ih
      induction N with
      | zero => simp
      | succ N ih =>
        simp only [Nat.count_succ, ih]
        split <;> split <;> split <;> omega
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
    omega

theorem tokensOf_le (e : Nat) : tokensOf k e ≤ (active k) := by unfold tokensOf; split; exacts [Nat.count_le _, Nat.zero_le _]

namespace Contract
variable (h : Contract k)
include h

theorem tokensOf_zero {e : Nat} (he : experts k ≤ e) : tokensOf k e = 0 := by
  unfold tokensOf; rw [ite_eq_right]; have := h.locals_; omega

theorem tilesOf_zero {e : Nat} (he : experts k ≤ e) : tilesOf k e = 0 := by
  unfold tilesOf; rw [h.tokensOf_zero he]
  have : 0 < tile k := h.tile_pos
  exact Nat.div_eq_of_lt (by omega)

theorem upTo_top {n : Nat} (hn : experts k ≤ n) : upTo k n = upTo k (experts k) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  clear hn
  induction m with
  | zero => rfl
  | succ m ih => rw [← Nat.add_assoc, upTo_succ, h.tilesOf_zero (by omega)]; exact ih

theorem upTo_le (n : Nat) : upTo k n ≤ tilesMost k := by
  have hT : 0 < tile k := h.tile_pos
  have key : ∀ n, ∃ p, p ≤ n ∧ p ≤ ((List.range n).map (tokensOf k)).sum ∧ upTo k n ≤ p + (((List.range n).map (tokensOf k)).sum - p) / tile k := by
    intro n
    induction n with
    | zero => exact ⟨0, le_rfl, by simp, by simp [upTo]⟩
    | succ n ih =>
      obtain ⟨p, h1, h2, h3⟩ := ih
      rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton, upTo_succ]
      generalize ((List.range n).map (tokensOf k)).sum = C at *
      unfold tilesOf
      rcases Nat.eq_zero_or_pos (tokensOf k n) with h0 | h0
      · refine ⟨p, by omega, by omega, ?_⟩
        rw [h0, Nat.div_eq_of_lt (show 0 + tile k - 1 < tile k by omega)]
        exact h3
      · refine ⟨p + 1, by omega, by omega, ?_⟩
        rw [show tokensOf k n + tile k - 1 = (tokensOf k n - 1) + tile k by omega, Nat.add_div_right _ hT, show C + tokensOf k n - (p + 1) = (C - p) + (tokensOf k n - 1) by omega]
        have : (C - p) / tile k + (tokensOf k n - 1) / tile k ≤ (C - p + (tokensOf k n - 1)) / tile k := Nat.div_add_div_le_add_div
        omega
  have top : ∀ n, upTo k n ≤ upTo k (experts k) := fun n => (Nat.le_total n (experts k)).elim upTo_mono fun hn => (h.upTo_top hn).le
  refine (top n).trans ?_
  obtain ⟨p, h1, h2, h3⟩ := key (experts k)
  have hC : ((List.range (experts k)).map (tokensOf k)).sum ≤ (active k) := by
    refine le_trans (List.sum_le_sum fun e _ => ?_) (Nat.le.intro (tokens_sum (id_ k) ((active k)) (experts k)))
    unfold tokensOf; split; exacts [le_rfl, Nat.zero_le _]
  replace hC := hC.trans (active_le k)
  refine h3.trans ?_
  unfold tilesMost
  generalize ((List.range (experts k)).map (tokensOf k)).sum = C at *
  have hm : p ≤ min (experts k) (tokens k) := by omega
  generalize min (experts k) (tokens k) = m at *
  have e : tokens k - p ≤ (tokens k - m) + (m - p) * tile k := by
    have : m - p ≤ (m - p) * tile k := Nat.le_mul_of_pos_right _ hT
    omega
  have := Nat.div_le_div_right (c := tile k) (show C - p ≤ _ from (Nat.sub_le_sub_right hC p).trans e)
  rw [Nat.add_mul_div_right _ _ hT] at this
  omega

theorem active_lt : active k < 2 ^ 31 := (active_le k).trans_lt h.tokens_lt
theorem upTo_lt (n : Nat) : upTo k n < 2 ^ 31 := (h.upTo_le n).trans_lt (h.tilesMost_le.trans_lt h.places_lt)

/-- An expert's tiles hold its tokens. -/
theorem tiles_hold (e : Nat) : upTo k e * tile k + tokensOf k e ≤ upTo k (e + 1) * tile k := by
  have hT : 0 < tile k := h.tile_pos
  rw [upTo_succ, Nat.add_mul]
  have := Nat.div_add_mod (tokensOf k e + tile k - 1) (tile k)
  have := Nat.mod_lt (tokensOf k e + tile k - 1) hT
  unfold tilesOf
  rw [Nat.mul_comm (tile k)] at *
  omega

theorem upTo_places (n : Nat) : upTo k n * tile k ≤ places k := Nat.mul_le_mul_right _ (h.upTo_le n)

theorem up_tokens {x : Nat} (hx : x ≤ (active k)) : up k x = (x + tile k - 1) / tile k := by
  have hT := h.tile_pos
  have h1 := h.places_
  have h2 := h.tokens_le
  have h3 := active_le k
  have key : x + tile k - 1 < 2 ^ 31 := by omega
  have e : ((x + tile k) % 2 ^ 32 + 4294967295) % 2 ^ 32 = x + tile k - 1 := by omega
  have hd := (Nat.div_le_self (x + tile k - 1) (tile k)).trans_lt key
  have ho : ofInt 32 (((x + tile k - 1) / tile k : Nat) : Int) = (x + tile k - 1) / tile k := by
    generalize (x + tile k - 1) / tile k = z at *
    clear e key h2 h1 hT; unfold ofInt; omega
  unfold up
  rw [e]
  dsimp only
  split
  · change ofInt 32 ((toInt 32 (x + tile k - 1)).tdiv (toInt 32 (tile k))) = _
    rw [toInt_small key, toInt_small h.tile_lt, ← Int.ofNat_tdiv]; exact ho
  · rw [toInt_small key, ← Int.natCast_ediv]; exact ho

theorem up_tokensOf (e : Nat) : up k (tokensOf k e) = tilesOf k e := h.up_tokens (tokensOf_le e)
end Contract
#print axioms Contract.up_tokensOf
end Lachesis.Llama4RoutingNext
