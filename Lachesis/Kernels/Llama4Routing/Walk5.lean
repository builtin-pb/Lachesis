import Kernels.Llama4Routing.Walk4

/-! # The tiles, whole -/

namespace Lachesis.Llama4Routing
open Front Flow

theorem first_pad {e b L : Nat} (he : e < 2 ^ 31) (hb : b ≤ e) :
    let p := AluOp.apply (.max 32 true) [AluOp.apply (.min 32 true) [e, L], b]
    b ≤ p ∧ p ≤ e := by
  have h1 : AluOp.apply (.min 32 true) [e, L] = if toInt 32 L < toInt 32 e then L % 2 ^ 32 else e % 2 ^ 32 := by simp [AluOp.apply, Cmp.on, Cmp.test]
  have h2 (q : Nat) : AluOp.apply (.max 32 true) [q, b] = if toInt 32 q < toInt 32 b then b % 2 ^ 32 else q % 2 ^ 32 := by simp [AluOp.apply, Cmp.on, Cmp.test]
  simp only [h1, h2]
  unfold toInt
  split_ifs <;> omega

attribute [local irreducible] par bits toInt tokens experts log tile start locals places tilesMost blocks flag up ident

variable {k : KLaunch} {d : KDecoded} {t : Thread k}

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

/-- Tiles of a power of two. -/
theorem tiles3 (h : Setup k d) (hf : par k 1 1 ≠ 0) {x off m K : Nat} {T : Tree} (hx : Arr.tokenAt.addr k ≠ 0) (next : Go k d t K 439 m (keep3 k t) T) : ∀ r i z : Nat, Tile k t.1.val x off i z → tilesMost k - z ≤ r → ∀ D, Before k t x off i D →
    Go k d t (K + r * (300 + 40 * tile k) + 2) 187 m ((124, z) :: (167, t.1.val + i * k.grid.1) :: (166, (off * tile k % 2 ^ 32 + x) % 2 ^ 32) :: (133, log k) :: keepT k t x off) (.free 14 (TileRegion k t.1.val t.2.val x off) D T) := by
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
    have fin : ∀ D', Padded k (Named k t.2.val x off z D) (padFrom k x off z) ((z + 1) * tile k) D' → Go k d t (N + 8) 433 m (keepP k t x off (t.1.val + i * k.grid.1) ((off * tile k % 2 ^ 32 + x) % 2 ^ 32)) (.free 14 (TileRegion k t.1.val t.2.val x off) D' T) := by
      intro D' hD'
      have hN' := hD.next hz (words_all hD').1 (words_all hD').2
      go to t.1.val + (i + 1) * k.grid.1 by
        rw [a_add, e1]
      go
      go to z + k.grid.1 by
        rw [a_add, e2]
      go 2
      refine Go.bra (h.text t) rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
      · rw [ind_ne, Nat.mod_eq_of_lt (a := z + k.grid.1) (by omega), Nat.mod_eq_of_lt (a := tilesMost k) (by omega)] at hq
        exact (ih (i + 1) _ (e3 hq.1 hq.2) (less hr hm (Nat.zero_lt_of_lt hc)) _ hN').close (by omega) (by stay)
      · rw [ind_eq, Nat.mod_eq_of_lt (a := z + k.grid.1) (by omega), Nat.mod_eq_of_lt (a := tilesMost k) (by omega)] at hq
        exact (next.leave (hN'.all hz hq)).close (by omega) (by stay)
    have hT := h.host.tile_pos
    have hzT : (z + 1) * tile k = z * tile k + tile k := Nat.succ_mul _ _
    have hle : (z + 1) * tile k ≤ places k := h.host.most_mul ▸ Nat.mul_le_mul_right _ hm
    refine Go.mono (n := N + 8 + (170 + 40 * tile k) + 30) ?_ (by rw [hN, Nat.succ_mul r]; omega)
    go to 4 * z by
      exact a_wides (by omega)
    go to Arr.batch.addr k + 4 * z by
      exact a_add4 (by omega)
    refine Go.stWord h .batch z rfl rfl rfl rfl hb (by omega) (fun _ => ofInt_add (by omega) (by omega)) (Nat.mod_eq_of_lt batchOf_lt) ⟨i, z, hz, .inl ⟨⟨hb, rfl⟩, rfl⟩⟩ ?_
    go to z + 1 by
      rw [a_add]; omega
    go to (z + 1) * tile k by
      rw [h.host.shl hf]; exact Nat.mod_eq_of_lt (by omega)
    go to limitOf k x off z by
      rfl
    go to Arr.limit.addr k + 4 * z by
      exact a_add4 (by omega)
    refine Go.stWord h .limit z rfl rfl rfl rfl hl (by omega) (fun _ => ofInt_add (by omega) (by omega)) (Nat.mod_eq_of_lt limitOf_lt) ⟨i, z, hz, .inr (.inl ⟨⟨hl, rfl⟩, rfl⟩)⟩ ?_
    go to z * tile k by
      rw [a_sub, hzT]; unfold ofInt; omega
    go to padFrom k x off z by
      rfl
    have hD0 : Padded k (Named k t.2.val x off z D) (padFrom k x off z) (padFrom k x off z) (Named k t.2.val x off z D) := ⟨fun _ _ h => h, fun r h1 h2 => by omega⟩
    change Go _ _ _ _ _ _ _ (.free _ _ (Named k t.2.val x off z D) _)
    revert hP fin hD0
    generalize padFrom k x off z = p
    intro hP fin hD
    have hi := hP.hi
    have hlo := hP.lo
    go to ind ((z + 1) * tile k ≤ p) by
      exact a_ges' (by omega) (by omega)
    refine Go.bra (h.text t) rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
    · rw [ind_ne] at hq
      exact (pad353 h fin hP (.inr (by omega)) hD).close (by omega) (by stay)
    · rw [ind_eq] at hq
      go
      exact (pad200 h fin ((z + 1) * tile k - p) hP (by omega) le_rfl hD).close (by omega) (by stay)

/-- The registers of the loop without the flag, at its `i`-th turn: it begins with tile `a`, whose end `s` is. -/
def keepO (k : KLaunch) (t : Thread k) (x off i : Nat) : Regs :=
  (194, t.1.val + i * k.grid.1) :: (191, (off * tile k % 2 ^ 32 + x) % 2 ^ 32) :: (187, ((t.1.val + off) % 2 ^ 32 + 1) * tile k) :: (188, k.grid.1 * tile k % 2 ^ 32) ::
    (189, ((t.1.val + off) % 2 ^ 32 + 1) * tile k % 2 ^ 16) :: (190, k.grid.1 * tile k % 2 ^ 32 % 2 ^ 16) :: (192, i) :: (193, i % 2 ^ 16) :: keepT k t x off

theorem sar_zero {x : Nat} (hx : x < 2 ^ 32) : AluOp.apply (.shr 32 true) [x, 0] = x := by
  change ofInt 32 (toInt 32 x / 2 ^ 0) = x
  rw [pow_zero, Int.ediv_one]; unfold ofInt toInt; split <;> omega

theorem cvt16 {x : Nat} : AluOp.apply (.cvt 16 32 false) [x] = x % 2 ^ 16 := by
  change x % 2 ^ 32 % 2 ^ 16 = _; omega

/-- The end of the `i`-th tile, as the kernel reckons it from the first's. -/
theorem end_eq {i g a z T : Nat} (h : z = a + i * g) : (z + 1) * T = (a + 1) * T + i * (g * T) := by subst h; ring
theorem mad32 {i g a z T : Nat} (h : z = a + i * g) (hl : (z + 1) * T < 2 ^ 32) : AluOp.apply (.madLo 32) [g * T % 2 ^ 32, i, (a + 1) * T] = (z + 1) * T := by
  change (g * T % 2 ^ 32 * i + (a + 1) * T) % 2 ^ 32 = _
  have := ((Nat.mod_modEq (g * T) (2 ^ 32)).mul_right i).add_right ((a + 1) * T)
  rw [this, show g * T * i + (a + 1) * T = (z + 1) * T by rw [end_eq h]; ring]
  exact Nat.mod_eq_of_lt hl
theorem mad16 {i g a z T : Nat} (h : z = a + i * g) : AluOp.apply (.madLo 16) [i % 2 ^ 16, g * T % 2 ^ 32 % 2 ^ 16, (a + 1) * T % 2 ^ 16] = (z + 1) * T % 2 ^ 16 := by
  change ((i % 2 ^ 16) * (g * T % 2 ^ 32 % 2 ^ 16) + (a + 1) * T % 2 ^ 16) % 2 ^ 16 = _
  rw [Nat.mod_mod_of_dvd _ (show 2 ^ 16 ∣ 2 ^ 32 by norm_num)]
  have := ((Nat.mod_modEq i (2 ^ 16)).mul (Nat.mod_modEq (g * T) (2 ^ 16))).add (Nat.mod_modEq ((a + 1) * T) (2 ^ 16))
  rw [this, show i * (g * T) + (a + 1) * T = (z + 1) * T by rw [end_eq h]; ring]

section
variable (h : Setup k d) {x off m N i z a0 : Nat} {T : Tree} {D0 : Words}
  (fin : ∀ D, Padded k D0 a0 ((z + 1) * tile k) D → Go k d t N 344 m (keepO k t x off i) (.free 14 (TileRegion k t.1.val t.2.val x off) D T))
include h fin

/-- The last one, two or three. The code that would store sixteen or eight at a time is never come to. -/
theorem tail259 {p : Nat} (hP : Pads k t.1.val x off i z ((z + 1) * tile k) p) (h4 : (z + 1) * tile k - p < 4) {D : Words} (hD : Padded k D0 a0 p D) :
    Go k d t (N + 50) 259 m ((201, p) :: (197, (z + 1) * tile k) :: keepO k t x off i) (.free 14 (TileRegion k t.1.val t.2.val x off) D T) := by
  have hle := hP.le h
  have hhi := hP.hi
  have e32 := mad32 (T := tile k) hP.one.far (by omega)
  have e16 := mad16 (T := tile k) hP.one.far
  generalize (z + 1) * tile k = e at *
  go to ind (e ≤ p) by
    exact a_ges' (by omega) (by omega)
  refine Go.bra (h.text t) rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
  · rw [ind_ne] at hq; exact (fin _ (hD.to (by omega))).close (by omega) (by stay)
  rw [ind_eq] at hq
  go to e by
    exact e32
  go to e - p by
    rw [a_sub]; unfold ofInt; omega
  go to 2 ^ 32 + p - e by
    rw [a_sub]; unfold ofInt; omega
  go 2
  refine Go.bra (h.text t) rfl rfl rfl (fun hq' => ?_) (fun hq' => ?_)
  swap
  · rw [ind_eq] at hq'; exact (hq' (by omega)).elim
  go to e - p by
    exact (and_pow (e - p) 4 (by decide)).trans (by omega)
  go
  refine Go.bra (h.text t) rfl rfl rfl (fun he => ?_) (fun _ => ?_)
  · rw [ind_ne] at he; omega
  go to p % 2 ^ 16 by
    exact cvt16
  go to e % 2 ^ 16 by
    exact e16
  go to e - p by
    change ofInt 16 (((e % 2 ^ 16 : Nat) : Int) - (p % 2 ^ 16 : Nat)) = _; unfold ofInt; omega
  go to e - p by
    change (e - p) % 2 ^ 16 % 2 ^ 32 = _; omega
  go to e - p by
    exact (and_pow (e - p) 4 (by decide)).trans (by omega)
  go to e - p - 1 by
    rw [a_add]; omega
  go to e - p by
    exact (and_pow (e - p) 3 (by decide)).trans (by omega)
  go
  refine Go.bra (h.text t) rfl rfl rfl (fun hq' => ?_) (fun hq' => ?_)
  swap
  · rw [ind_eq] at hq'; exact (hq' (by omega)).elim
  go
  refine Go.bra (h.text t) rfl rfl rfl (fun he => ?_) (fun _ => ?_)
  · rw [ind_ne] at he; omega
  go to e - p by
    exact (and_pow (e - p) 2 (by decide)).trans (by omega)
  go
  refine Go.bra (h.text t) rfl rfl rfl (fun hq' => ?_) (fun hq' => ?_)
  swap
  · rw [ind_eq] at hq'; exact (hq' (by omega)).elim
  go
  refine Go.bra (h.text t) rfl rfl rfl (fun he => ?_) (fun _ => ?_)
  · rw [ind_ne] at he; omega
  go to 4 * p by
    exact a_wides (by omega)
  go to Arr.tokenAt.addr k + 4 * p by
    exact a_add4 (by omega)
  go
  refine Go.pad h hP p rfl rfl rfl rfl rfl (fun _ => ofInt_add (by omega) (by omega)) hD (by omega) fun D hD => ?_
  go
  refine Go.bra (h.text t) rfl rfl rfl (fun hq1 => ?_) (fun hq1 => ?_)
  · rw [ind_ne] at hq1; exact (fin _ (hD.to (by omega))).close (by omega) (by stay)
  rw [ind_eq] at hq1
  go
  refine Go.pad h hP (p + 1) rfl rfl rfl rfl rfl (fun _ => ofInt_add (by omega) (by omega)) hD (by omega) fun D hD => ?_
  go
  refine Go.bra (h.text t) rfl rfl rfl (fun hq2 => ?_) (fun hq2 => ?_)
  · rw [ind_ne] at hq2; exact (fin _ (hD.to (by omega))).close (by omega) (by stay)
  rw [ind_eq] at hq2
  go
  refine Go.pad h hP (p + 2) rfl rfl rfl rfl rfl (fun _ => ofInt_add (by omega) (by omega)) hD (by omega) fun D hD => ?_
  exact (fin _ (hD.to (by omega))).close (by omega) (by stay)

/-- Four at a time, once the address is a multiple of sixteen bytes. -/
theorem pad251 : ∀ (r : Nat) {p : Nat}, Pads k t.1.val x off i z ((z + 1) * tile k) p → (Arr.tokenAt.addr k + 4 * p) % 16 = 0 → p + 4 ≤ (z + 1) * tile k → (z + 1) * tile k - p ≤ r → ∀ {D : Words}, Padded k D0 a0 p D →
    Go k d t (N + 60 + 20 * r) 251 m ((201, p) :: (212, (z + 1) * tile k - p) :: (197, (z + 1) * tile k) :: keepO k t x off i) (.free 14 (TileRegion k t.1.val t.2.val x off) D T) := by
  intro r
  induction r with
  | zero => intro p _ _ h4 h0; omega
  | succ r ih =>
    intro p hP h16 h4 hr D hD
    have := hP.le h
    have hl : Arr.tokenAt.len k = places k := rfl
    obtain ⟨N', hN⟩ : ∃ N', N' = N + 60 + 20 * r := ⟨_, rfl⟩
    refine Go.mono (n := N' + 12) ?_ (by omega)
    go to 4 * p by
      exact a_wides (by omega)
    go to Arr.tokenAt.addr k + 4 * p by
      exact a_add4 (by omega)
    go
    refine Go.stFree h rfl rfl rfl rfl (h.quadAt t hP.given (i := p) (by omega) (fun _ => ofInt_add (b := Arr.tokenAt.addr k + 4 * p) (by omega) (by omega)) (by change ofInt 64 _ % 16 = 0; rw [ofInt_add (b := Arr.tokenAt.addr k + 4 * p) (by omega) (by omega)]; exact h16)) ?_ (D' := fun f n => D f n ∨ ∃ r, p ≤ r ∧ r < p + 4 ∧ f = word k .tokenAt r ∧ n = 2 ^ 32 - 1) ?_ ?_
    · simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_cons, List.not_mem_nil, or_false]
      rintro z (rfl | rfl | rfl | rfl)
      · exact hP.word (le_refl _) (by omega)
      · exact hP.word (by omega) (by omega)
      · exact hP.word (by omega) (by omega)
      · exact hP.word (by omega) (by omega)
    · rintro f n (h | ⟨r, h1, h2, rfl, rfl⟩)
      · exact .inl h
      · right
        have : r = p ∨ r = p + 1 ∨ r = p + 2 ∨ r = p + 3 := by omega
        rcases this with rfl | rfl | rfl | rfl <;> simp
    have hD : Padded k D0 a0 (p + 4) (fun f n => D f n ∨ ∃ r, p ≤ r ∧ r < p + 4 ∧ f = word k .tokenAt r ∧ n = 2 ^ 32 - 1) :=
      ⟨fun f n h => .inl (hD.1 f n h), fun r h1 h2 => (Nat.lt_or_ge r p).elim (fun h => .inl (hD.2 r h1 h)) fun h => .inr ⟨r, h, h2, rfl, rfl⟩⟩
    have hP' := hP.up (q := p + 4) (by omega) (by omega)
    have tl {D} (hD : Padded k D0 a0 (p + 4) D) (h4 : (z + 1) * tile k - (p + 4) < 4) := tail259 h fin hP' h4 hD
    generalize (z + 1) * tile k = e at *
    go to p + 4 by
      rw [a_add]; omega
    go to e - (p + 4) by
      rw [a_add]; omega
    go
    refine Go.bra (h.text t) rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
    · rw [ind_ne, toInt_lt (by omega), toInt_lt (by omega)] at hq
      exact (ih hP' (by omega) (by omega) (by omega) hD).close (by omega) (by stay)
    · rw [ind_eq, toInt_lt (by omega), toInt_lt (by omega)] at hq
      exact (tl hD (by omega)).close (by omega) (by stay)

theorem pad248 {p : Nat} (hP : Pads k t.1.val x off i z ((z + 1) * tile k) p) (ha : (Arr.tokenAt.addr k + 4 * p) % 16 = 0 ∨ p = (z + 1) * tile k) {D : Words} (hD : Padded k D0 a0 p D) :
    Go k d t (N + 70 + 20 * ((z + 1) * tile k - p)) 248 m ((201, p) :: (197, (z + 1) * tile k) :: keepO k t x off i) (.free 14 (TileRegion k t.1.val t.2.val x off) D T) := by
  have := hP.le h
  have hi := hP.hi
  obtain ⟨N', hN⟩ : ∃ N', N' = N + 60 + 20 * ((z + 1) * tile k - p) := ⟨_, rfl⟩
  refine Go.mono (n := N' + 6) ?_ (by omega)
  go to (z + 1) * tile k - p by
    rw [a_sub]; unfold ofInt; omega
  go
  refine Go.bra (h.text t) rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
  · rw [ind_ne, toInt_lt (by omega), toInt_lt (by omega)] at hq
    exact (tail259 h fin hP (by omega) hD).close (by omega) (by stay)
  rw [ind_eq, toInt_lt (by omega), toInt_lt (by omega)] at hq
  exact (pad251 h fin ((z + 1) * tile k - p) hP (by omega) (by omega) le_rfl hD).close (by omega) (by stay)

/-- One at a time, until the address is a multiple of sixteen bytes. -/
theorem pad235 : ∀ (r : Nat) {p : Nat}, Pads k t.1.val x off i z ((z + 1) * tile k) p → p < (z + 1) * tile k → (z + 1) * tile k - p ≤ r → ∀ {D : Words}, Padded k D0 a0 p D →
    Go k d t (N + 80 + 40 * r) 235 m ((201, p) :: (197, (z + 1) * tile k) :: keepO k t x off i) (.free 14 (TileRegion k t.1.val t.2.val x off) D T) := by
  intro r
  induction r with
  | zero => intro p _ _ h0; omega
  | succ r ih =>
    intro p hP hlt hr D hD
    have := hP.le h
    obtain ⟨N', hN⟩ : ∃ N', N' = N + 80 + 40 * r := ⟨_, rfl⟩
    refine Go.mono (n := N' + 20) ?_ (by omega)
    go to p by
      exact a_cvts (by omega)
    go to 4 * p by
      exact a_wides (by omega)
    go to Arr.tokenAt.addr k + 4 * p by
      exact a_add4 (by omega)
    go to (Arr.tokenAt.addr k + 4 * p) % 16 by
      exact and_pow _ 4 (by decide)
    go
    refine Go.bra (h.text t) rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
    · rw [ind_ne] at hq
      exact (pad248 h fin hP (.inl (by omega)) hD).close (by omega) (by stay)
    go to 4 * p by
      exact a_shl64 (by omega)
    go to Arr.tokenAt.addr k + 4 * p by
      exact a_add4 (by omega)
    go
    refine Go.pad h hP p rfl rfl rfl rfl rfl (fun _ => ofInt_add (by omega) (by omega)) hD ⟨le_refl _, hlt⟩ fun D hD => ?_
    have hP' := hP.up (q := p + 1) (by omega) (by omega)
    go to p + 1 by
      rw [a_add]; omega
    go
    refine Go.bra (h.text t) rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
    · rw [ind_ne, toInt_lt (by omega), toInt_lt (by omega)] at hq
      exact (ih hP' (by omega) (by omega) hD).close (by omega) (by stay)
    · rw [ind_eq, toInt_lt (by omega), toInt_lt (by omega)] at hq
      exact (pad248 h fin hP' (.inr (by omega)) hD).close (by omega) (by stay)
end

/-- Tiles without the flag. -/
theorem tiles4 (h : Setup k d) {x off m K : Nat} {T : Tree} (hx : Arr.tokenAt.addr k ≠ 0) (next : Go k d t K 439 m (keep3 k t) T) : ∀ r i z : Nat, Tile k t.1.val x off i z → tilesMost k - z ≤ r → ∀ D, Before k t x off i D →
    Go k d t (K + r * (300 + 40 * tile k) + 2) 224 m ((124, z) :: keepO k t x off i) (.free 14 (TileRegion k t.1.val t.2.val x off) D T) := by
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
    have hfar := hz.far
    have hi : i ≤ z := by rw [hfar]; exact (Nat.le_mul_of_pos_right i (Nat.zero_lt_of_lt hc)).trans (Nat.le_add_left _ _)
    have fin : ∀ D', Padded k (Named k t.2.val x off z D) (padFrom k x off z) ((z + 1) * tile k) D' → Go k d t (N + 10) 344 m (keepO k t x off i) (.free 14 (TileRegion k t.1.val t.2.val x off) D' T) := by
      intro D' hD'
      have hN' := hD.next hz (words_all hD').1 (words_all hD').2
      go to t.1.val + (i + 1) * k.grid.1 by
        rw [a_add, e1]
      go
      go to z + k.grid.1 by
        rw [a_add, e2]
      go 2
      go to i + 1 by
        rw [a_add]; omega
      go to (i + 1) % 2 ^ 16 by
        change (i % 2 ^ 16 + 1) % 2 ^ 16 = _; omega
      refine Go.bra (h.text t) rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
      · rw [ind_ne, Nat.mod_eq_of_lt (a := z + k.grid.1) (by omega), Nat.mod_eq_of_lt (a := tilesMost k) (by omega)] at hq
        exact (ih (i + 1) _ (e3 hq.1 hq.2) (less hr hm (Nat.zero_lt_of_lt hc)) _ hN').close (by omega) (by stay)
      · rw [ind_eq, Nat.mod_eq_of_lt (a := z + k.grid.1) (by omega), Nat.mod_eq_of_lt (a := tilesMost k) (by omega)] at hq
        refine Go.jump (h.text t) rfl rfl ?_
        exact (next.leave (hN'.all hz hq)).close (by omega) (by stay)
    have hT := h.host.tile_pos
    have hzT : (z + 1) * tile k = z * tile k + tile k := Nat.succ_mul _ _
    have hle : (z + 1) * tile k ≤ places k := h.host.most_mul ▸ Nat.mul_le_mul_right _ hm
    refine Go.mono (n := N + 10 + (100 + 40 * tile k) + 30) ?_ (by rw [hN, Nat.succ_mul r]; omega)
    go to 4 * z by
      exact a_wides (by omega)
    go to Arr.batch.addr k + 4 * z by
      exact a_add4 (by omega)
    refine Go.stWord h .batch z rfl rfl rfl rfl hb (by omega) (fun _ => ofInt_add (by omega) (by omega)) (Nat.mod_eq_of_lt batchOf_lt) ⟨i, z, hz, .inl ⟨⟨hb, rfl⟩, rfl⟩⟩ ?_
    go to (z + 1) * tile k by
      rw [a_mad, show tile k * z + tile k = (z + 1) * tile k by ring]; exact Nat.mod_eq_of_lt (by omega)
    go to limitOf k x off z by
      rfl
    go to Arr.limit.addr k + 4 * z by
      exact a_add4 (by omega)
    refine Go.stWord h .limit z rfl rfl rfl rfl hl (by omega) (fun _ => ofInt_add (by omega) (by omega)) (Nat.mod_eq_of_lt limitOf_lt) ⟨i, z, hz, .inr (.inl ⟨⟨hl, rfl⟩, rfl⟩)⟩ ?_
    go to z * tile k by
      rw [a_sub, hzT]; unfold ofInt; omega
    go to padFrom k x off z by
      rfl
    have hD0 : Padded k (Named k t.2.val x off z D) (padFrom k x off z) (padFrom k x off z) (Named k t.2.val x off z D) := ⟨fun _ _ h => h, fun r h1 h2 => by omega⟩
    change Go _ _ _ _ _ _ _ (.free _ _ (Named k t.2.val x off z D) _)
    revert hP fin hD0
    generalize padFrom k x off z = p
    intro hP fin hD
    have hi := hP.hi
    have hlo := hP.lo
    go to ind ((z + 1) * tile k ≤ p) by
      exact a_ges' (by omega) (by omega)
    refine Go.bra (h.text t) rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
    · rw [ind_ne] at hq
      exact (pad248 h fin hP (.inr (by omega)) hD).close (by omega) (by stay)
    · rw [ind_eq] at hq
      exact (pad235 h fin ((z + 1) * tile k - p) hP (by omega) le_rfl hD).close (by omega) (by stay)

/-- No tile is the thread's if the first is not. -/
theorem none_left {c u x off : Nat} (hq : toInt 32 (up k x) ≤ toInt 32 c ∨ tilesMost k ≤ (c + off) % 2 ^ 32) : ∀ f n, TileRegion k c u x off f n → noWords f n := by
  rintro f n ⟨i, z, hz, -⟩
  rcases hq with hq | hq
  · have := hz.mine 0 (Nat.zero_le _)
    rw [Nat.zero_mul, Nat.add_zero] at this
    exact absurd this (not_lt.2 hq)
  · exact absurd hz.most (not_lt.2 (hq.trans (hz.far ▸ Nat.le_add_right _ _)))

/-- **An expert's tiles**, whatever it counted. -/
theorem walkT (h : Setup k d) {w x off m K : Nat} {T : Tree} (next : Go k d t K 439 m (keep3 k t) T) :
    Go k d t (K + tilesMost k * (400 + 40 * tile k) + 100) 126 m (keep2 k t w x off) (if t.2.val < experts k then .free 14 (TileRegion k t.1.val t.2.val x off) noWords T else T) := by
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
  refine Go.bra (h.text t) rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
  · rw [ind_ne] at hq
    rw [ite_eq_right (show ¬t.2.val < experts k by omega)]
    exact next.close (by omega) (by stay)
  rw [ind_eq] at hq
  rw [ite_eq_left (show t.2.val < experts k by omega)]
  go 4
  refine Go.bra (h.text t) rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
  · rw [ind_ne, Nat.mod_mod, Nat.mod_eq_of_lt (a := tilesMost k) (by omega)] at hq
    exact (next.leave (none_left hq)).close (by omega) (by stay)
  rw [ind_eq, not_or, Int.not_le, Nat.not_le, Nat.mod_mod, Nat.mod_eq_of_lt (a := tilesMost k) (by omega)] at hq
  have hq0 := hq
  have h0 : Tile k t.1.val x off 0 ((t.1.val + off) % 2 ^ 32) := ⟨by omega, by rw [Nat.zero_mul, Nat.add_zero], hq.2, fun j hj => (by rw [Nat.le_zero.1 hj, Nat.zero_mul, Nat.add_zero]; exact hq.1), by rw [Nat.zero_mul, Nat.add_zero]⟩
  refine Go.arg2 h 112 rfl rfl rfl rfl (by decide) ?_
  go to batchOf k t.2.val by
    rw [batchOf, show start k = par k 112 4 by unfold start; rfl]; exact a_sub _ _
  go to batchOf k t.2.val by
    rw [h.host.stride]; exact sar_zero batchOf_lt
  refine Go.arg h 48 rfl rfl rfl rfl (by decide) ?_
  go
  refine Go.arg2 h 104 rfl rfl rfl rfl (by decide) ?_
  rw [show par k 104 4 = log k by unfold log; rfl, show par k (104 + 4) 4 = tile k by unfold tile; rfl]
  go
  go to off * tile k % 2 ^ 32 by
    rw [a_mul, Nat.mul_comm]
  refine Go.arg h 56 rfl rfl rfl rfl (by decide) ?_
  go
  refine Go.arg h 40 rfl rfl rfl rfl (by decide) ?_
  go 3
  have none : Before k t x off 0 noWords := fun i' _ _ _ hi => absurd hi (Nat.not_lt_zero _)
  have e1 : t.1.val + 0 * k.grid.1 = t.1.val := by rw [Nat.zero_mul, Nat.add_zero]
  have hK : tilesMost k * 100 ≤ tilesMost k * (300 + 40 * tile k) := Nat.mul_le_mul_left _ (by omega)
  have hK' : tilesMost k * 20 ≤ tilesMost k * (300 + 40 * tile k) := Nat.mul_le_mul_left _ (by omega)
  refine Go.bra (h.text t) rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
  · have hx : Arr.tokenAt.addr k ≠ 0 := by
      intro e; rw [ind_ne] at hq; exact hq (congrArg (· % 2 ^ 64) e)
    go
    refine Go.bra (h.text t) rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
    · have hm := hq0.2
      have hT := Nat.mul_le_mul_right (tile k) (show (t.1.val + off) % 2 ^ 32 + 1 ≤ tilesMost k from hm)
      rw [h.host.most_mul] at hT
      have hPl := h.host.places_lt
      go to ((t.1.val + off) % 2 ^ 32 + 1) * tile k by
        rw [a_mad, show tile k * ((t.1.val + off) % 2 ^ 32) + tile k = ((t.1.val + off) % 2 ^ 32 + 1) * tile k by ring]; exact Nat.mod_eq_of_lt (by omega)
      go to k.grid.1 * tile k % 2 ^ 32 by
        exact a_mul _ _
      go to ((t.1.val + off) % 2 ^ 32 + 1) * tile k % 2 ^ 16 by
        exact cvt16
      go to k.grid.1 * tile k % 2 ^ 32 % 2 ^ 16 by
        exact cvt16
      go 4
      exact (tiles4 h (x := x) (off := off) hx next (tilesMost k) 0 _ h0 (Nat.sub_le _ _) _ none).close (by omega) (by unfold keepO; rw [e1]; stay)
    · have hf : par k 1 1 ≠ 0 := fun e => ind_eq.1 hq (h.host.flag_iff.2 e)
      go to (off * tile k % 2 ^ 32 + x) % 2 ^ 32 by
        rw [h.host.shl hf, a_add]
      go
      exact (tiles3 h hf (x := x) (off := off) hx next (tilesMost k) 0 _ h0 (Nat.sub_le _ _) _ none).close (by omega) (by rw [e1]; stay)
  · have hx0 : Arr.tokenAt.addr k = 0 := by
      have := fa .tokenAt (em _).symm
      rw [ind_eq] at hq; by_contra hn; exact hq fun h => hn (by have h' : Arr.tokenAt.addr k % 2 ^ 64 = 0 := h; omega)
    go
    refine Go.bra (h.text t) rfl rfl rfl (fun hq => ?_) (fun hq => ?_)
    · go 2
      exact (tiles2 h (x := x) (off := off) hx0 next (tilesMost k) 0 _ h0 (Nat.sub_le _ _) _ none).close (by omega) (by rw [e1]; stay)
    · have hf : par k 1 1 ≠ 0 := fun e => ind_eq.1 hq (h.host.flag_iff.2 e)
      go to (off * tile k % 2 ^ 32 + x) % 2 ^ 32 by
        rw [h.host.shl hf, a_add]
      go
      exact (tiles1 h hf (x := x) (off := off) hx0 next (tilesMost k) 0 _ h0 (Nat.sub_le _ _) _ none).close (by omega) (by rw [e1]; stay)

end Lachesis.Llama4Routing
