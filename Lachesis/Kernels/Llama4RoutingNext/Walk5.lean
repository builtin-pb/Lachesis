import Kernels.Llama4RoutingNext.Walk4

/-! # The tiles, whole -/

namespace Lachesis.Llama4RoutingNext
open Front

theorem first_pad {e b L : Nat} (he : e < 2 ^ 31) (hb : b ≤ e) :
    let p := AluOp.apply (.max 32 true) [AluOp.apply (.min 32 true) [e, L], b]
    b ≤ p ∧ p ≤ e := by
  have h1 : AluOp.apply (.min 32 true) [e, L] = if toInt 32 L < toInt 32 e then L % 2 ^ 32 else e % 2 ^ 32 := by simp [AluOp.apply, Cmp.on, Cmp.test]
  have h2 (q : Nat) : AluOp.apply (.max 32 true) [q, b] = if toInt 32 q < toInt 32 b then b % 2 ^ 32 else q % 2 ^ 32 := by simp [AluOp.apply, Cmp.on, Cmp.test]
  simp only [h1, h2]
  unfold toInt
  split_ifs <;> omega

attribute [local irreducible] par bits toInt tokens experts log tile start locals places tilesMost blocks up ident

variable {k : KLaunch} {d : KDecoded} {t : Thread k} {cw : Nat} {ac : Nat} [hac : Fact (ac ≤ tokens k)]

theorem pads_first (h : Setup k d) {c x off i z : Nat} (hz : Tile k c x off i z) (hx : Arr.tokenAt.addr k ≠ 0) : Pads k c x off i z ((z + 1) * tile k) (padFrom k x off z) := by
  have h1 : (z + 1) * tile k ≤ places k := h.host.most_mul ▸ Nat.mul_le_mul_right _ hz.most
  have h2 := h.host.places_lt
  obtain ⟨a, b⟩ := first_pad (e := (z + 1) * tile k) (b := z * tile k) (L := (off * tile k % 2 ^ 32 + x) % 2 ^ 32) (by omega) (Nat.mul_le_mul_right _ (Nat.le_succ z))
  exact ⟨hz, hx, rfl, a, b, le_rfl⟩

/-- The words of a tile before its padding. -/
def Named (k : KLaunch) (e x off z : Nat) (D : Words) : Words := fun f n => (D f n ∨ (f = word k .batch z ∧ n = batchOf k e)) ∨ (f = word k .limit z ∧ n = limitOf k x off z)

theorem words_all {e x off z : Nat} {D D' : Words} (h : Padded k (Named k e x off z D) (padFrom k x off z) ((z + 1) * tile k) D') :
    (∀ f n, D f n → D' f n) ∧ ∀ f n, TileWords k e x off z (padFrom k x off z) f n → D' f n := by
  refine ⟨fun f n hf => h.1 _ _ (.inl (.inl hf)), ?_⟩
  rintro f n (⟨⟨-, rfl⟩, rfl⟩ | ⟨⟨-, rfl⟩, rfl⟩ | ⟨p, h1, h2, ⟨-, rfl⟩, rfl⟩)
  · exact h.1 _ _ (.inl (.inr ⟨rfl, rfl⟩))
  · exact h.1 _ _ (.inr ⟨rfl, rfl⟩)
  · exact h.2 p h1 h2

/-- Tiles, with their places. -/
theorem tiles3 (h : Setup k d) {x off m K : Nat} {T : Tree} (hx : Arr.tokenAt.addr k ≠ 0) (next : Go k d t cw K 1309 m (keep3 k ac t) T) : ∀ r i z : Nat, Tile k t.1.val x off i z → tilesMost k - z ≤ r → ∀ D, Before k t x off i D →
    Go k d t cw (K + r * (300 + 40 * tile k) + 2) 165 m ((124, z) :: (150, t.1.val + i * k.grid.1) :: (149, (off * tile k % 2 ^ 32 + x) % 2 ^ 32) :: (38, log k) :: keepT k ac t x off) (.free 14 (TileRegion k t.1.val t.2.val x off) D T) := by
  have hg : k.grid.1 ≤ 1024 := by rw [h.host.grid1]; omega
  have hc := h.cta t
  have hM := h.host.tilesMost_le.trans_lt h.host.places_lt
  have hPl := h.host.places_lt
  have hb : Arr.batch.addr k ≠ 0 := fun e => by have := h.host.given _ e; simp at this
  have hl : Arr.limit.addr k ≠ 0 := fun e => by have := h.host.given _ e; simp at this
  have lb : Arr.batch.len k = tilesMost k := rfl
  have ll : Arr.limit.len k = tilesMost k := rfl
  have ab := h.addr_le hb
  have al := h.addr_le hl
  intro r
  induction r with
  | zero => intro i z hz hr D _; have := hz.most; omega
  | succ r ih =>
    intro i z hz hr D hD
    have hm := hz.most
    obtain ⟨e1, e2, e3⟩ := hz.next hg hc hM
    obtain ⟨N, hN⟩ : ∃ N, N = K + r * (300 + 40 * tile k) + 2 := ⟨_, rfl⟩
    have hP := pads_first h hz hx
    have fin : ∀ D', Padded k (Named k t.2.val x off z D) (padFrom k x off z) ((z + 1) * tile k) D' → Go k d t cw (N + 8) 276 m (keepP k ac t x off (t.1.val + i * k.grid.1) ((off * tile k % 2 ^ 32 + x) % 2 ^ 32)) (.free 14 (TileRegion k t.1.val t.2.val x off) D' T) := by
      intro D' hD'
      have hN' := hD.next hz (words_all hD').1 (words_all hD').2
      go to t.1.val + (i + 1) * k.grid.1 by
        rw [a_add, e1]
      go
      go to z + k.grid.1 by
        rw [a_add, e2]
      go 2
      refine Go.bra (q := 165) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
      · rw [ind_ne, Nat.mod_eq_of_lt (a := z + k.grid.1) (by omega), Nat.mod_eq_of_lt (a := tilesMost k) (by omega)] at hq
        exact (ih (i + 1) _ (e3 hq.1 hq.2) (less hr hm (Nat.zero_lt_of_lt hc)) _ hN').close (by omega) (by stay)
      · rw [ind_eq, Nat.mod_eq_of_lt (a := z + k.grid.1) (by omega), Nat.mod_eq_of_lt (a := tilesMost k) (by omega)] at hq
        refine Go.jump h rfl rfl ?_
        exact (next.leave (hN'.all hz hq)).close (by omega) (by stay)
    have hT := h.host.tile_pos
    have hzT : (z + 1) * tile k = z * tile k + tile k := Nat.succ_mul _ _
    have hle : (z + 1) * tile k ≤ places k := h.host.most_mul ▸ Nat.mul_le_mul_right _ hm
    refine Go.mono (n := N + 8 + (170 + 40 * tile k) + 30) ?_ (by rw [hN, Nat.succ_mul r]; omega)
    go
    go to 4 * z by
      exact a_wides (by omega)
    go to Arr.batch.addr k + 4 * z by
      exact a_add4 (by omega)
    refine Go.stWord h .batch z rfl rfl rfl rfl hb (by omega) (fun _ => disp64 (by omega) (by omega)) (Nat.mod_eq_of_lt batchOf_lt) ⟨i, z, hz, .inl ⟨⟨hb, rfl⟩, rfl⟩⟩ ?_
    go to z + 1 by
      rw [a_add]; omega
    go
    go to (z + 1) * tile k by
      rw [a_mad, show tile k * z + tile k = (z + 1) * tile k by ring]; exact Nat.mod_eq_of_lt (by omega)
    go to (z + 1) * tile k by
      rw [a_sel_ind]; split
      · rfl
      · rename_i hn; rw [h.host.shl fun e => hn (h.host.flag_iff.2 e)]; exact Nat.mod_eq_of_lt (by omega)
    go to limitOf k x off z by
      rfl
    go to Arr.limit.addr k + 4 * z by
      exact a_add4 (by omega)
    refine Go.stWord h .limit z rfl rfl rfl rfl hl (by omega) (fun _ => disp64 (by omega) (by omega)) (Nat.mod_eq_of_lt limitOf_lt) ⟨i, z, hz, .inr (.inl ⟨⟨hl, rfl⟩, rfl⟩)⟩ ?_
    go to z * tile k by
      rw [a_sub, hzT]; unfold ofInt; omega
    go to padFrom k x off z by
      rfl
    have hD0 : Padded k (Named k t.2.val x off z D) (padFrom k x off z) (padFrom k x off z) (Named k t.2.val x off z D) := ⟨fun _ _ h => h, fun r h1 h2 => by omega⟩
    change Go _ _ _ _ _ _ _ _ (.free _ _ (Named k t.2.val x off z D) _)
    revert hP fin hD0
    generalize padFrom k x off z = p
    intro hP fin hD
    have hi := hP.hi
    have hlo := hP.lo
    go to ind ((z + 1) * tile k ≤ p) by
      exact a_ges' (by omega) (by omega)
    refine Go.bra (q := 195) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
    · rw [ind_ne] at hq
      exact (pad195 h fin hP (.inr (by omega)) hD).close (by omega) (by stay)
    · rw [ind_eq] at hq
      go
      exact (pad181 h fin ((z + 1) * tile k - p) hP (by omega) le_rfl hD).close (by omega) (by stay)

theorem sar_zero {x : Nat} (hx : x < 2 ^ 32) : AluOp.apply (.shr 32 true) [x, 0] = x := by
  change ofInt 32 (toInt 32 x / 2 ^ 0) = x
  rw [pow_zero, Int.ediv_one]; unfold ofInt toInt; split <;> omega

/-- No tile is the thread's if the first is not. -/
theorem none_left {c u x off : Nat} (hq : toInt 32 (up k x) ≤ toInt 32 c ∨ tilesMost k ≤ (c + off) % 2 ^ 32) : ∀ f n, TileRegion k c u x off f n → noWords f n := by
  rintro f n ⟨i, z, hz, -⟩
  rcases hq with hq | hq
  · have := hz.mine 0 (Nat.zero_le _)
    rw [Nat.zero_mul, Nat.add_zero] at this
    exact absurd this (not_lt.2 hq)
  · exact absurd hz.most (not_lt.2 (hq.trans (hz.far ▸ Nat.le_add_right _ _)))

/-- **An expert's tiles**, whatever it counted. -/
theorem walkT (h : Setup k d) {w x off m K : Nat} {T : Tree} (next : Go k d t cw K 1309 m (keep3 k ac t) T) :
    Go k d t cw (K + tilesMost k * (400 + 40 * tile k) + 100) 133 m (keep2 k ac t w x off) (if t.2.val < experts k then .free 14 (TileRegion k t.1.val t.2.val x off) noWords T else T) := by
  have ht := h.tid t
  have hE := h.host.experts_
  have hc := h.cta t
  have hg : k.grid.1 ≤ 1024 := by rw [h.host.grid1]; omega
  have hM := h.host.tilesMost_le.trans_lt h.host.places_lt
  have hp := h.host.pw
  have hb : Arr.batch.addr k ≠ 0 := fun e => by have := h.host.given _ e; simp at this
  have hl : Arr.limit.addr k ≠ 0 := fun e => by have := h.host.given _ e; simp at this
  have fa (x : Arr) (hx : x.addr k ≠ 0 ∨ x.addr k = 0) : x.addr k < 2 ^ 64 := by
    rcases hx with hx | hx
    · have h1 := h.addr_le hx
      have : 0 < x.len k := by cases x <;> simp only [Arr.len] <;> first | exact h.host.tilesMost_pos | exact h.host.tilesMost_pos.trans_le h.host.tilesMost_le | (have := h.host.tokens_; have := h.host.experts_pos; omega)
      omega
    · omega
  obtain ⟨N, hN⟩ : ∃ N, N = K + tilesMost k * (300 + 40 * tile k) := ⟨_, rfl⟩
  have hsum : tilesMost k * (400 + 40 * tile k) = tilesMost k * (300 + 40 * tile k) + tilesMost k * 100 := by ring
  refine Go.mono (n := N + 98) ?_ (by omega)
  go to ind (experts k ≤ t.2.val) by
    exact a_ges' (by omega) (by omega)
  refine Go.bra (q := 1309) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
  · rw [ind_ne] at hq
    rw [ite_eq_right (show ¬t.2.val < experts k by omega)]
    exact next.close (by omega) (by stay)
  rw [ind_eq] at hq
  rw [ite_eq_left (show t.2.val < experts k by omega)]
  go 4
  refine Go.bra (q := 1309) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
  · rw [ind_ne, Nat.mod_mod, Nat.mod_eq_of_lt (a := tilesMost k) (by omega)] at hq
    exact (next.leave (none_left hq)).close (by omega) (by stay)
  rw [ind_eq, not_or, Int.not_le, Nat.not_le, Nat.mod_mod, Nat.mod_eq_of_lt (a := tilesMost k) (by omega)] at hq
  have hq0 := hq
  have h0 : Tile k t.1.val x off 0 ((t.1.val + off) % 2 ^ 32) := ⟨by omega, by rw [Nat.zero_mul, Nat.add_zero], hq.2, fun j hj => (by rw [Nat.le_zero.1 hj, Nat.zero_mul, Nat.add_zero]; exact hq.1), by rw [Nat.zero_mul, Nat.add_zero]⟩
  refine Go.arg2 h 120 rfl rfl rfl rfl (by decide) ?_
  rw [show par k 120 4 = tile k by unfold tile; rfl, show par k (120 + 4) 4 = start k by unfold start; rfl]
  go to batchOf k t.2.val by
    rw [batchOf]; exact a_sub _ _
  refine Go.arg h 128 rfl rfl rfl rfl (by decide) ?_
  go to batchOf k t.2.val by
    rw [h.host.stride]; exact sar_zero batchOf_lt
  refine Go.arg h 48 rfl rfl rfl rfl (by decide) ?_
  go
  go
  go to off * tile k % 2 ^ 32 by
    rw [a_mul, Nat.mul_comm]
  refine Go.arg h 56 rfl rfl rfl rfl (by decide) ?_
  go
  refine Go.arg h 40 rfl rfl rfl rfl (by decide) ?_
  go
  refine Go.arg h 176 rfl rfl rfl rfl (by decide) ?_
  rw [h.host.fill]
  go
  refine Go.arg h 32 rfl rfl rfl rfl (by decide) ?_
  go
  refine Go.arg h 180 rfl rfl rfl rfl (by decide) ?_
  go
  have none : Before k t x off 0 noWords := fun i' _ _ _ hi => absurd hi (Nat.not_lt_zero _)
  have e1 : t.1.val + 0 * k.grid.1 = t.1.val := by rw [Nat.zero_mul, Nat.add_zero]
  have hK : tilesMost k * 100 ≤ tilesMost k * (300 + 40 * tile k) := Nat.mul_le_mul_left _ (by omega)
  have hK' : tilesMost k * 20 ≤ tilesMost k * (300 + 40 * tile k) := Nat.mul_le_mul_left _ (by omega)
  refine Go.bra (q := 318) h rfl rfl rfl (fun hq => ?_) (fun _ => ?_)
  · exact (hq (by rfl)).elim
  go
  refine Go.bra (q := 283) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
  · have hx0 : Arr.tokenAt.addr k = 0 := by
      have := fa .tokenAt (em _).symm
      rw [ind_ne] at hq; have h' : Arr.tokenAt.addr k % 2 ^ 64 = 0 := hq; omega
    go
    refine Go.bra (q := 302) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
    · go 2
      exact (tiles2 h (x := x) (off := off) hx0 next (tilesMost k) 0 _ h0 (Nat.sub_le _ _) _ none).close (by omega) (by rw [e1]; stay)
    · have hf : par k 1 1 ≠ 0 := fun e => ind_eq.1 hq (h.host.flag_iff.2 e)
      go to (off * tile k % 2 ^ 32 + x) % 2 ^ 32 by
        rw [h.host.shl hf, a_add]
      go
      exact (tiles1 h hf (x := x) (off := off) hx0 next (tilesMost k) 0 _ h0 (Nat.sub_le _ _) _ none).close (by omega) (by rw [e1]; stay)
  · have hx : Arr.tokenAt.addr k ≠ 0 := by
      intro e; rw [ind_eq] at hq; exact hq (congrArg (· % 2 ^ 64) e)
    go
    go to off * tile k % 2 ^ 32 by
      rw [a_sel_ind]; split
      · rfl
      · rename_i hn; exact h.host.shl fun e => hn (h.host.flag_iff.2 e)
    go to (off * tile k % 2 ^ 32 + x) % 2 ^ 32 by
      rw [a_add]
    go
    exact (tiles3 h (x := x) (off := off) hx next (tilesMost k) 0 _ h0 (Nat.sub_le _ _) _ none).close (by omega) (by rw [e1]; stay)

end Lachesis.Llama4RoutingNext
