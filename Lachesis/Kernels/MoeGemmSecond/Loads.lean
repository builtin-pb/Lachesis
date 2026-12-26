import Kernels.MoeGemmSecond.Arith

/-! # The tiles that a block takes, and that their copies read what the host wrote -/

namespace Lachesis.MoeGemmSecond
open Front

section
variable {k : KLaunch} {d : KDecoded}

theorem mbs_le (h : Setup k d) {g : Nat} (hg : g < 32) : 128 * mbs k g ≤ M k := by
  have : (count k g + 127) / 128 * 128 ≤ M k := h.host.fits g hg
  unfold mbs; omega

theorem pre_le (h : Setup k d) : ∀ {g : Nat}, g ≤ 32 → 128 * pre k g ≤ g * M k
  | 0, _ => by simp [pre]
  | g + 1, hg => by
    have h1 := pre_le h (g := g) (by omega)
    have h2 := mbs_le h (g := g) (by omega)
    rw [Nat.add_mul, pre]; omega

theorem pre_mono : ∀ {g g' : Nat}, g ≤ g' → pre k g ≤ pre k g' := fun {g g'} hg => by
  induction hg with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (Nat.le_add_right _ _)

theorem roomM (h : Setup k d) : 0 < M k ∧ 4 ∣ M k ∧ M k < 2 ^ 26 := by have := h.host.room; omega
theorem pre_small (h : Setup k d) {g : Nat} (hg : g ≤ 32) : 56 * pre k g + 1024 < 2 ^ 30 := by
  have h1 := pre_le h (g := 32) (Nat.le_refl _)
  have h2 := pre_mono (k := k) hg
  have h3 := h.host.room
  omega

/-- Tile `i` is expert `G`'s. -/
structure Here (k : KLaunch) (i G : Nat) : Prop where
  lt : G < 32
  lo : 56 * pre k G ≤ i
  hi : i < 56 * pre k (G + 1)

theorem expert_here {i G : Nat} (hG : Here k i G) : ∀ f g, G < g + f → g ≤ G → expert k i f g = G
  | 0, g, h, h' => by omega
  | f + 1, g, h, h' => by
    unfold expert
    split
    · rename_i hi
      by_contra hn
      have := pre_mono (k := k) (show g + 1 ≤ G by omega)
      have := hG.lo; omega
    · rename_i hi
      refine expert_here hG f (g + 1) (by omega) ?_
      by_contra hn
      obtain rfl : g = G := by omega
      exact hi hG.hi
theorem Here.expert {i G : Nat} (hG : Here k i G) : expertOf k i = G := expert_here hG 32 0 (by have := hG.lt; omega) (Nat.zero_le _)

/-- Tile `i`'s numbers. -/
structure TileAt (k : KLaunch) (i G m r ω X Y : Nat) : Prop where
  em : m = mbs k G
  er : r = i - 56 * pre k G
  width : ω = min 16 (56 - 16 * (r / (16 * m)))
  pos : 0 < m
  rlt : r < 56 * m
  mle : 128 * m ≤ M k
  q : r / (16 * m) < 4
  wide : 8 ≤ ω ∧ ω ≤ 16 ∧ 16 * (r / (16 * m)) + ω ≤ 56
  col : r % (16 * m) % ω < ω
  row : r % (16 * m) / ω < m
  eX : X = 128 * (r / (16 * m) * 16 + r % (16 * m) % ω)
  eY : Y = G * M k + 128 * (r % (16 * m) / ω)
  y : tileY k i = Y
  x : tileX k i = X
  yb : G * M k + M k ≤ 32 * M k

theorem Here.tile (h : Setup k d) {i G : Nat} (hG : Here k i G) : ∃ m r ω X Y, TileAt k i G m r ω X Y := by
  have e : 56 * pre k (G + 1) = 56 * pre k G + 56 * mbs k G := by rw [pre]; omega
  have hr : i - 56 * pre k G < 56 * mbs k G := by have := hG.lo; have := hG.hi; omega
  have hp : 0 < mbs k G := by omega
  have hq : (i - 56 * pre k G) / (16 * mbs k G) < 4 := Nat.div_lt_of_lt_mul (by omega)
  have hw : widOf k i = min 16 (56 - 16 * ((i - 56 * pre k G) / (16 * mbs k G))) := by rw [widOf, inExpert, hG.expert]
  refine ⟨_, _, _, _, _, rfl, rfl, hw, hp, hr, mbs_le h hG.lt, hq, by omega, Nat.mod_lt _ (by omega), ?_, rfl, rfl, ?_, ?_, ?_⟩
  · refine Nat.div_lt_of_lt_mul ?_
    have h1 := Nat.mod_lt (i - 56 * pre k G) (show 0 < 16 * mbs k G by omega); have h2 := Nat.div_add_mod (i - 56 * pre k G) (16 * mbs k G)
    generalize (i - 56 * pre k G) / (16 * mbs k G) = q at *
    obtain rfl | rfl | rfl | rfl : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 := by omega
    all_goals rw [hw]; norm_num; omega
  · rw [tileY, rowOf, inExpert, hG.expert, Nat.mul_comm]
  · rw [tileX, colOf, inExpert, hG.expert]
  · have := Nat.mul_le_mul_right (M k) (show G + 1 ≤ 32 from hG.lt)
    rw [Nat.add_mul, Nat.one_mul] at this; exact this

variable {i G m r ω X Y : Nat}

theorem TileAt.low (hT : TileAt k i G m r ω X Y) : X + 128 ≤ 7168 ∧ X % 128 = 0 ∧ 128 * (r % (16 * m) / ω) + 128 ≤ M k ∧ 128 * (r % (16 * m) / ω) + 128 ≤ tiled k G := by
  have h1 := hT.q; have h2 := hT.row; have h3 := hT.mle; have h6 := hT.wide; have h7 := hT.col
  have h5 : tiled k G = 128 * m := by rw [hT.em]; unfold tiled mbs; omega
  refine ⟨?_, ?_, by omega, by omega⟩ <;> rw [hT.eX] <;> omega

theorem src_tokens (hG : Here k i G) (hT : TileAt k i G m r ω X Y) {c g it x y : Nat} (hi : i = c + 148 * it) (hg : g / 16 = it) (ex : x = 128 * (g % 16)) (ey : y = Y + 64 * (c % 2)) : srcOf k c g .tokens = (.tokens, x, y) := by
  subst hi hg ex ey; simp only [srcOf, hT.y]
theorem src_weights (hG : Here k i G) (hT : TileAt k i G m r ω X Y) {c g it x y : Nat} (hi : i = c + 148 * it) (hg : g / 16 = it) (ex : x = 128 * (g % 16)) (ey : y = 7168 * G + X) : srcOf k c g .weights = (.weights, x, y) := by
  subst hi hg ex ey; simp only [srcOf, hT.x, hG.expert]
theorem src_sfa (hG : Here k i G) (hT : TileAt k i G m r ω X Y) {c g it x y : Nat} (hi : i = c + 148 * it) (hg : g / 16 = it) (ex : x = 128 * (r % (16 * m) / ω)) (ey : y = 4 * G + g % 16 / 4) : srcOf k c g .tokenScales = (.tokenScales, x, y) := by
  have e : rowOf k i = r % (16 * m) / ω := by
    have := hT.width; rw [hT.er, hT.em] at this
    rw [rowOf, inExpert, hG.expert, widOf, inExpert, hG.expert, ← this, ← hT.er, ← hT.em]
  subst hi hg ex ey; simp only [srcOf, e, hG.expert]
theorem src_sfb (hG : Here k i G) (hT : TileAt k i G m r ω X Y) {c g it x y : Nat} (hi : i = c + 148 * it) (hg : g / 16 = it) (ex : x = X) (ey : y = 4 * G + g % 16 / 4) : srcOf k c g .weightScales = (.weightScales, x, y) := by
  subst hi hg ex ey; simp only [srcOf, hT.x, hG.expert]

theorem within_tokens (h : Setup k d) (hG : Here k i G) (hT : TileAt k i G m r ω X Y) {j c : Nat} (hj : j < 16) (hc : c < 2) : Within k .tokens (128 * j) (Y + 64 * c) := by
  obtain ⟨h1, h2, h3, h4⟩ := hT.low; have h5 := hT.yb; have h6 := h.host.room; have h7 := hT.eY
  refine ⟨?_, ?_, ?_, ?_⟩
  · change 128 * j + 128 ≤ 2048; omega
  · change Y + 64 * c + 64 ≤ 32 * M k; omega
  · change (128 * j * 1 + (Y + 64 * c) * (1 * 2048)) % 16 = 0; omega
  · omega
theorem written_tokens (hG : Here k i G) (hT : TileAt k i G m r ω X Y) {j c : Nat} (hj : j < 16) (hc : c < 2) (h : Setup k d) :
    ∀ q1 < Mat.tokens.box.2.1, ∀ q0 < Mat.tokens.box.1, ∀ e < Mat.tokens.elem, ∃ p w, k.Written p w ∧ p ≤ (Mat.tokens.plane k).from_ (128 * j) (Y + 64 * c) q0 q1 e ∧ (Mat.tokens.plane k).from_ (128 * j) (Y + 64 * c) q0 q1 e < p + w := by
  intro q1 h1 q0 h0 e he
  change q1 < 64 at h1; change q0 < 128 at h0; change e < 1 at he
  obtain ⟨-, -, -, h4⟩ := hT.low
  refine ⟨_, _, h.host.tokens G hG.lt, ?_⟩
  change Mat.tokens.base k + G * M k * 2048 ≤ Mat.tokens.base k + ((128 * j + q0) * 1 + (Y + 64 * c + q1) * (1 * 2048)) + e ∧ Mat.tokens.base k + ((128 * j + q0) * 1 + (Y + 64 * c + q1) * (1 * 2048)) + e < Mat.tokens.base k + G * M k * 2048 + tiled k G * 2048
  rw [hT.eY]; omega

theorem within_weights (hG : Here k i G) (hT : TileAt k i G m r ω X Y) {j : Nat} (hj : j < 16) : Within k .weights (128 * j) (7168 * G + X) := by
  obtain ⟨h1, h2, h3, h4⟩ := hT.low; have := hG.lt
  refine ⟨?_, ?_, ?_, by omega⟩
  · change 128 * j + 128 ≤ 2048; omega
  · change 7168 * G + X + 128 ≤ 32 * 7168; omega
  · change (128 * j * 1 + (7168 * G + X) * (1 * 2048)) % 16 = 0; omega
theorem written_all (h : Setup k d) {a : Mat} (ha : a ∈ [Mat.weights, .weightScales]) {x y : Nat} (hw : Within k a x y) :
    ∀ q1 < a.box.2.1, ∀ q0 < a.box.1, ∀ e < a.elem, ∃ p w, k.Written p w ∧ p ≤ (a.plane k).from_ x y q0 q1 e ∧ (a.plane k).from_ x y q0 q1 e < p + w :=
  fun _ h1 _ h0 _ he => ⟨_, _, h.host.weights a ha, hw.byte h0 h1 he⟩

theorem within_sfa (h : Setup k d) (hG : Here k i G) (hT : TileAt k i G m r ω X Y) {j : Nat} (hj : j < 4) : Within k .tokenScales (128 * (r % (16 * m) / ω)) (4 * G + j) := by
  obtain ⟨h1, h2, h3, h4⟩ := hT.low; have := hG.lt; have h6 := roomM h
  refine ⟨?_, ?_, ?_, by omega⟩
  · change _ + 128 ≤ M k; omega
  · change 4 * G + j + 1 ≤ 32 * 4; omega
  · change (128 * (r % (16 * m) / ω) * 4 + (4 * G + j) * (4 * M k)) % 16 = 0
    obtain ⟨z, hz⟩ := h6.2.1
    rw [hz, show (4 * G + j) * (4 * (4 * z)) = 16 * ((4 * G + j) * z) by ring]; omega
theorem written_sfa (h : Setup k d) (hG : Here k i G) (hT : TileAt k i G m r ω X Y) {j : Nat} (hj : j < 4) :
    ∀ q1 < Mat.tokenScales.box.2.1, ∀ q0 < Mat.tokenScales.box.1, ∀ e < Mat.tokenScales.elem, ∃ p w, k.Written p w ∧ p ≤ (Mat.tokenScales.plane k).from_ (128 * (r % (16 * m) / ω)) (4 * G + j) q0 q1 e ∧ (Mat.tokenScales.plane k).from_ (128 * (r % (16 * m) / ω)) (4 * G + j) q0 q1 e < p + w := by
  intro q1 h1 q0 h0 e he
  change q1 < 1 at h1; change q0 < 128 at h0; change e < 4 at he
  obtain ⟨-, -, -, h4⟩ := hT.low
  obtain rfl : q1 = 0 := by omega
  refine ⟨_, _, h.host.tokenScales G hG.lt j hj, ?_⟩
  change Mat.tokenScales.base k + (4 * G + j) * (4 * M k) ≤ Mat.tokenScales.base k + ((128 * (r % (16 * m) / ω) + q0) * 4 + (4 * G + j) * (4 * M k)) + e ∧ Mat.tokenScales.base k + ((128 * (r % (16 * m) / ω) + q0) * 4 + (4 * G + j) * (4 * M k)) + e < Mat.tokenScales.base k + (4 * G + j) * (4 * M k) + 4 * tiled k G
  generalize (4 * G + j) * (4 * M k) = z
  omega
theorem within_sfb (hG : Here k i G) (hT : TileAt k i G m r ω X Y) {j : Nat} (hj : j < 4) : Within k .weightScales X (4 * G + j) := by
  obtain ⟨h1, h2, h3, h4⟩ := hT.low; have := hG.lt
  refine ⟨?_, ?_, ?_, by omega⟩
  · change X + 128 ≤ 7168; omega
  · change 4 * G + j + 1 ≤ 32 * 4; omega
  · change (X * 4 + (4 * G + j) * (4 * 7168)) % 16 = 0; omega
theorem within_out (h : Setup k d) (hG : Here k i G) (hT : TileAt k i G m r ω X Y) {j c : Nat} (hj : j < 8) (hc : c < 2) : Within k .out (X + 64 * c) (Y + 16 * j) := by
  obtain ⟨h1, h2, h3, h4⟩ := hT.low; have h5 := hT.yb; have h6 := h.host.room; have h7 := hT.eY
  refine ⟨?_, ?_, ?_, by omega⟩
  · change X + 64 * c + 64 ≤ 7168; omega
  · change Y + 16 * j + 16 ≤ 32 * M k; omega
  · change ((X + 64 * c) * 2 + (Y + 16 * j) * (2 * 7168)) % 16 = 0; omega
end
end Lachesis.MoeGemmSecond
