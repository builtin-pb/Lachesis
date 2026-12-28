import Kernels.Llama4RoutingNext.Walk2

/-! # An expert's tiles -/

namespace Lachesis.Llama4RoutingNext
open Front

attribute [local irreducible] par bits toInt tokens experts log tile start locals places tilesMost blocks up ident

variable {k : KLaunch} {d : KDecoded} {t : Thread k} {cw : Nat} {ac : Nat} [hac : Fact (ac ≤ tokens k)] {K : Nat}

/-- What stays for the tokens. -/
def keep3 (k : KLaunch) (ac : Nat) (t : Thread k) : Regs :=
  [(3, k.grid.1), (4, 262144), (5, t.2.val), (9, par k 0 1), (17, 1), (18, ac), (20, blocks ac), (24, experts k), (29, tile k), (36, tilesMost k), (96, 4 * t.2.val), (103, t.1.val)]

theorem Tile.next {c x off i z : Nat} (hg : k.grid.1 ≤ 1024) (hc : c < k.grid.1) (hM : tilesMost k < 2 ^ 31) (h : Tile k c x off i z) :
    (c + i * k.grid.1 + k.grid.1) % 2 ^ 32 = c + (i + 1) * k.grid.1 ∧ ((c + (i + 1) * k.grid.1) + off) % 2 ^ 32 = z + k.grid.1 ∧
      (c + (i + 1) * k.grid.1 < up k x → z + k.grid.1 < tilesMost k → Tile k c x off (i + 1) (z + k.grid.1)) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have := up_lt k x
  have e : (i + 1) * k.grid.1 = i * k.grid.1 + k.grid.1 := Nat.succ_mul _ _
  rw [e]
  generalize i * k.grid.1 = y at *
  exact ⟨by omega, by omega, fun h6 h7 => ⟨by rw [e]; omega, h7, by rw [e]; exact h6, by rw [e]; omega⟩⟩

/-- The tiles before the `i`-th are written, in the words `D`. -/
def Before (k : KLaunch) (t : Thread k) (x off i : Nat) (D : Words) : Prop := ∀ i' z' f n, i' < i → Tile k t.1.val x off i' z' → TileWords k t.2.val x off z' (padFrom k x off z') f n → D f n

theorem Tile.same {c x off i z z' : Nat} (h : Tile k c x off i z) (h' : Tile k c x off i z') : z = z' := h.z_eq.trans h'.z_eq.symm

theorem Before.next {t : Thread k} {x off i z : Nat} {D D' : Words} (h : Before k t x off i D) (hz : Tile k t.1.val x off i z) (hD : ∀ f n, D f n → D' f n)
    (hw : ∀ f n, TileWords k t.2.val x off z (padFrom k x off z) f n → D' f n) : Before k t x off (i + 1) D' := fun i' z' f n hi ht hf => by
  rcases (Nat.lt_succ_iff.1 hi).lt_or_eq with hi | rfl
  · exact hD _ _ (h i' z' f n hi ht hf)
  · rw [ht.same hz] at hf; exact hw _ _ hf

theorem batchOf_lt {e : Nat} : batchOf k e < 2 ^ 32 := by unfold batchOf ofInt; omega
theorem limitOf_lt {x off z : Nat} : limitOf k x off z < 2 ^ 32 := by
  have h1 (e L : Nat) : AluOp.apply (.min 32 true) [e, L] = if toInt 32 L < toInt 32 e then L % 2 ^ 32 else e % 2 ^ 32 := by simp [AluOp.apply, Cmp.on, Cmp.test]
  rw [limitOf, h1]; split <;> exact Nat.mod_lt _ (by norm_num)

/-- A tile's words where the map from places to tokens is left out. -/
theorem words_two {e x off z p0 : Nat} {D : Words} (h0 : Arr.tokenAt.addr k = 0) (hb : D (word k .batch z) (batchOf k e)) (hl : D (word k .limit z) (limitOf k x off z)) :
    ∀ f n, TileWords k e x off z p0 f n → D f n := by
  rintro f n (⟨⟨-, rfl⟩, rfl⟩ | ⟨⟨-, rfl⟩, rfl⟩ | ⟨p, -, -, ⟨h, -⟩, -⟩)
  · exact hb
  · exact hl
  · exact (h h0).elim

/-- After the last tile, all are written. -/
theorem Before.all {t : Thread k} {x off i z : Nat} {D : Words} (h : Before k t x off (i + 1) D) (hz : Tile k t.1.val x off i z)
    (hq : ¬(t.1.val + (i + 1) * k.grid.1 < up k x ∧ z + k.grid.1 < tilesMost k)) : ∀ f n, TileRegion k t.1.val t.2.val x off f n → D f n := by
  rintro f n ⟨i', z', ht, hf⟩
  refine h i' z' f n (Nat.lt_of_not_le fun hi => hq ⟨(Nat.add_le_add_left (Nat.mul_le_mul_right _ hi) _).trans_lt ht.mine, ?_⟩) ht hf
  have h1 := ht.far; have h2 := hz.far; have h3 := ht.most
  have := Nat.mul_le_mul_right k.grid.1 hi
  rw [Nat.succ_mul] at this
  omega

/-- The registers of the tiles' loops. -/
def keepT (k : KLaunch) (ac : Nat) (t : Thread k) (x off : Nat) : Regs :=
  (38, x) :: (48, up k x) :: (95, off) :: (130, batchOf k t.2.val) :: (132, Arr.batch.addr k) :: (136, Arr.limit.addr k) :: (137, Arr.tokenAt.addr k) :: (138, Arr.tokenAt.addr k) :: (144, k.grid.1) ::
    (21, par k 1 1) :: (34, log k) :: (126, tile k) :: (134, off * tile k % 2 ^ 32) :: keep3 k ac t

theorem less {M z G r : Nat} (hr : M - z ≤ r + 1) (hm : z < M) (hG : 0 < G) : M - (z + G) ≤ r := by omega

/-- Without the places' map: the tiles' experts and limits alone. -/
theorem tiles1 (h : Setup k d) (hf : par k 1 1 ≠ 0) {x off m : Nat} {T : Tree} (h0 : Arr.tokenAt.addr k = 0) (next : Go k d t cw K 1311 m (keep3 k ac t) T) : ∀ r i z : Nat, Tile k t.1.val x off i z → tilesMost k - z ≤ r → ∀ D, Before k t x off i D →
    Go k d t cw (K + r * 20 + 2) 289 m ((123, z) :: (206, t.1.val + i * k.grid.1) :: (205, (off * tile k % 2 ^ 32 + x) % 2 ^ 32) :: (34, log k) :: keepT k ac t x off) (.free 14 (TileRegion k t.1.val t.2.val x off) D T) := by
  have hg : k.grid.1 ≤ 1024 := by rw [h.host.grid1]; omega
  have hc := h.cta t
  have hM := h.host.tilesMost_le.trans_lt h.host.places_lt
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
    have hu := up_lt k x
    obtain ⟨e1, e2, e3⟩ := hz.next hg hc hM
    obtain ⟨N, hN⟩ : ∃ N, N = K + r * 20 + 2 := ⟨_, rfl⟩
    have hle : (z + 1) * tile k ≤ places k := h.host.most_mul ▸ Nat.mul_le_mul_right _ hm
    have hPl := h.host.places_lt
    refine Go.mono (n := N + 18) ?_ (by omega)
    go to 4 * z by
      exact a_wide (by omega)
    go to Arr.batch.addr k + 4 * z by
      exact a_add4 (by omega)
    refine Go.stWord h .batch z rfl rfl rfl rfl hb (by omega) (fun _ => disp64 (by omega) (by omega)) (Nat.mod_eq_of_lt batchOf_lt) ⟨i, z, hz, .inl ⟨⟨hb, rfl⟩, rfl⟩⟩ ?_
    go to z + 1 by
      rw [a_add]; omega
    go to (z + 1) * tile k by
      rw [h.host.shl hf]; exact Nat.mod_eq_of_lt (by omega)
    go to limitOf k x off z by
      rfl
    go to Arr.limit.addr k + 4 * z by
      exact a_add4 (by omega)
    refine Go.stWord h .limit z rfl rfl rfl rfl hl (by omega) (fun _ => disp64 (by omega) (by omega)) (Nat.mod_eq_of_lt limitOf_lt) ⟨i, z, hz, .inr (.inl ⟨⟨hl, rfl⟩, rfl⟩)⟩ ?_
    go to t.1.val + (i + 1) * k.grid.1 by
      rw [a_add, e1]
    go
    go to z + k.grid.1 by
      rw [a_add, e2]
    go 2
    refine Go.bra (q := 289) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
    · rw [ind_ne, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hu, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hq
      exact (ih (i + 1) _ (e3 hq.1 hq.2) (less hr hm (Nat.zero_lt_of_lt hc)) _ (hD.next hz (fun f n h => .inl (.inl h)) (words_two h0 (.inl (.inr ⟨rfl, rfl⟩)) (.inr ⟨rfl, rfl⟩)))).close (by omega) (by stay)
    · rw [ind_eq, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hu, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hq
      refine Go.jump h rfl rfl ?_
      exact (next.leave (Before.all (hD.next hz (fun f n h => .inl (.inl h)) (words_two h0 (.inl (.inr ⟨rfl, rfl⟩)) (.inr ⟨rfl, rfl⟩))) hz hq)).close (by omega) (by stay)

/-- The same without the flag. -/
theorem tiles2 (h : Setup k d) {x off m : Nat} {T : Tree} (h0 : Arr.tokenAt.addr k = 0) (next : Go k d t cw K 1311 m (keep3 k ac t) T) : ∀ r i z : Nat, Tile k t.1.val x off i z → tilesMost k - z ≤ r → ∀ D, Before k t x off i D →
    Go k d t cw (K + r * 20 + 2) 306 m ((123, z) :: (217, t.1.val + i * k.grid.1) :: (216, (off * tile k % 2 ^ 32 + x) % 2 ^ 32) :: keepT k ac t x off) (.free 14 (TileRegion k t.1.val t.2.val x off) D T) := by
  have hg : k.grid.1 ≤ 1024 := by rw [h.host.grid1]; omega
  have hc := h.cta t
  have hM := h.host.tilesMost_le.trans_lt h.host.places_lt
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
    have hu := up_lt k x
    obtain ⟨e1, e2, e3⟩ := hz.next hg hc hM
    obtain ⟨N, hN⟩ : ∃ N, N = K + r * 20 + 2 := ⟨_, rfl⟩
    have hle : (z + 1) * tile k ≤ places k := h.host.most_mul ▸ Nat.mul_le_mul_right _ hm
    have hPl := h.host.places_lt
    refine Go.mono (n := N + 18) ?_ (by omega)
    go to 4 * z by
      exact a_wide (by omega)
    go to Arr.batch.addr k + 4 * z by
      exact a_add4 (by omega)
    refine Go.stWord h .batch z rfl rfl rfl rfl hb (by omega) (fun _ => disp64 (by omega) (by omega)) (Nat.mod_eq_of_lt batchOf_lt) ⟨i, z, hz, .inl ⟨⟨hb, rfl⟩, rfl⟩⟩ ?_
    go to (z + 1) * tile k by
      rw [a_mad, show tile k * z + tile k = (z + 1) * tile k by ring]; exact Nat.mod_eq_of_lt (by omega)
    go to limitOf k x off z by
      rfl
    go to Arr.limit.addr k + 4 * z by
      exact a_add4 (by omega)
    refine Go.stWord h .limit z rfl rfl rfl rfl hl (by omega) (fun _ => disp64 (by omega) (by omega)) (Nat.mod_eq_of_lt limitOf_lt) ⟨i, z, hz, .inr (.inl ⟨⟨hl, rfl⟩, rfl⟩)⟩ ?_
    go to t.1.val + (i + 1) * k.grid.1 by
      rw [a_add, e1]
    go
    go to z + k.grid.1 by
      rw [a_add, e2]
    go 2
    refine Go.bra (q := 306) h rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
    · rw [ind_ne, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hu, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hq
      exact (ih (i + 1) _ (e3 hq.1 hq.2) (less hr hm (Nat.zero_lt_of_lt hc)) _ (hD.next hz (fun f n h => .inl (.inl h)) (words_two h0 (.inl (.inr ⟨rfl, rfl⟩)) (.inr ⟨rfl, rfl⟩)))).close (by omega) (by stay)
    · rw [ind_eq, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hu, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hq
      refine Go.jump h rfl rfl ?_
      exact (next.leave (Before.all (hD.next hz (fun f n h => .inl (.inl h)) (words_two h0 (.inl (.inr ⟨rfl, rfl⟩)) (.inr ⟨rfl, rfl⟩))) hz hq)).close (by omega) (by stay)

end Lachesis.Llama4RoutingNext
