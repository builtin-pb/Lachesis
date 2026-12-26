import Kernels.Gemm.SumsLoads
import Kernels.Gemm.Tiles

/-! # Which rows and columns a block finds in its stages

The four blocks load for each other. Together their copies give each block its own 128 rows, and each pair its 128 columns, half of them in each of its blocks.
-/

namespace Lachesis.Gemm.Sums
open Front Exec Quarter

variable {k : KLaunch} {d : KDecoded} {E : Type} {W : World k d E} {t u : Thread k} {i i' j j' v c c' p g : Nat} {x x' : Entry} {y y' : Ev Loc} {e a b r s w i0 : E} {l : Loc}

/-- **The blocks of a cluster are at one square**: `256 D` is its first row, `256 A` its first column, and a block's rank tells its half both ways. -/
theorem square_at (h : Setup k d) {a : Nat → Nat} (hc : c < k.nctas) (hr : Real k a v) : ∃ D A, ∀ c' < k.nctas, bl k c' 0 = bl k c 0 →
    slice k c' a v = 0 ∧ firstRow k c' a v = 256 * D ∧ ownRow k c' a v = 256 * D + 128 * (rk k c' % 2) ∧ firstCol k c' a v = 256 * A + 128 * (rk k c' / 2) := by
  obtain ⟨q, hq, e, ex, ey, h0, h1⟩ := square h hc hr
  refine ⟨if turned k then cy k q / 2 else cx k q / 2, if turned k then cx k q / 2 else cy k q / 2, fun c' hc' hb => ?_⟩
  have e' : corner k c' a v = (cx k q, cy k q, 0) := by
    obtain ⟨q', -, e', -, -, h0', h1'⟩ := square h hc' hr
    rw [e']
    suffices q' = q by rw [this]
    cases v with
    | zero => rw [h0 rfl, h0' rfl, hb]
    | succ v => exact Option.some.inj (Option.some.inj ((h1' v rfl).symm.trans (h1 v rfl)))
  obtain ⟨-, px, py, -⟩ := h.place hq
  have hrk := (h.place hc').2.2.2
  have hg := h.host.grid; have hM := h.host.rows; have hN := h.host.columns
  have key : down2 k c' a v = 2 * (if turned k then cy k q / 2 else cx k q / 2) + cx k c' % 2 ∧ across2 k c' a v = 2 * (if turned k then cx k q / 2 else cy k q / 2) + cy k c' % 2 ∧
      (if turned k then cy k q / 2 else cx k q / 2) < 2 ^ 23 ∧ (if turned k then cx k q / 2 else cy k q / 2) < 2 ^ 23 := by
    unfold down2 across2
    rw [e']
    generalize cx k q = X at *; generalize cy k q = Y at *
    clear e e' h0 h1 hrk
    by_cases ht : turned k <;> simp only [ht, ite_true, ite_false] at hg ⊢ <;> rw [hg] at px py <;> simp only [down, across] at px py <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> omega
  obtain ⟨k1, k2, k3, k4⟩ := key
  unfold slice firstRow ownRow firstCol
  rw [e', hrk, k1, k2]
  generalize (if turned k then cy k q / 2 else cx k q / 2) = D at *; generalize (if turned k then cx k q / 2 else cy k q / 2) = A at *
  have b1 := Nat.mod_lt (cx k c') (show 2 > 0 by decide); have b2 := Nat.mod_lt (cy k c') (show 2 > 0 by decide)
  generalize cx k c' % 2 = x at *; generalize cy k c' % 2 = y at *
  refine ⟨rfl, ?_, by omega, by omega⟩
  rw [Nat.div_eq_of_lt (show 2 * D + x < 2 ^ 31 by omega), Nat.add_zero, Nat.mod_eq_of_lt (show 2 * D + x < 2 ^ 32 by omega), Nat.mod_eq_of_lt (show (2 * D + x) * 128 < 2 ^ 32 by omega)]
  omega

/-- A copy of a step, with its tile. -/
theorem tile_at {l0 L : Nat} {a : Nat → Nat} {ds : List Nat} {o o' : Nat} {b : Arr} {X Y Z : Nat} (h : x ∈ Stg.fill1 k c l0 L a v j) (hx : x.act = .load ds o o' b X Y Z) :
    X = 128 * j ∧ Z = slice k c a v ∧ (b = .tokens ∧ ds = rowTo k c ∧ (o = rowsAt ((v * steps k + j) % 8) + (if rk k c = 3 then 8192 else 0) ∧ Y = firstRow k c a v + (if rk k c % 2 = 0 then 128 else if rk k c = 3 then 64 else 0) ∨
      rk k c % 2 = 0 ∧ o = rowsAt ((v * steps k + j) % 8) + 8192 ∧ Y = firstRow k c a v + 192) ∨ b = .weight ∧ ds = [mate (rk k c)] ∧ o = colsAt ((v * steps k + j) % 8) ∧ Y = firstCol k c a v + if rk k c % 2 = 0 then 64 else 0) := by
  unfold Stg.fill1 load1 at h
  generalize (if j < 8 then 448 else 504) = n at *
  dsimp only at h
  simp only [List.mem_append, List.mem_ite_nil_right, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with (((rfl | ⟨-, rfl⟩) | rfl | rfl) | ⟨hr, rfl⟩) | rfl <;> cases hx
  · exact ⟨rfl, rfl, .inl ⟨rfl, rfl, .inl ⟨rfl, rfl⟩⟩⟩
  · exact ⟨rfl, rfl, .inl ⟨rfl, rfl, .inr ⟨hr, rfl, rfl⟩⟩⟩
  · exact ⟨rfl, rfl, .inr ⟨rfl, rfl, rfl, rfl⟩⟩

theorem spot_lt {b : Arr} (hb : b = .tokens ∨ b = .weight) {q1 q0 : Nat} (h1 : q1 < 64) (h0 : q0 < 128) : b.spot q1 q0 0 < 8192 := by
  rcases hb with rfl | rfl
  all_goals
    rw [spot_swz]; refine swz_lt (.inl rfl) ?_
    simp only [Arr.box, Arr.elem]; omega
/-- The second 64 rows lie behind the first. -/
theorem spot_half {q1 q0 : Nat} : Arr.tokens.spot (64 + q1) q0 0 = 8192 + Arr.tokens.spot q1 q0 0 := by
  rw [spot_swz, spot_swz, ← swz_add (S := Arr.tokens.turn) (.inl rfl) (by decide)]
  congr 1; simp only [Arr.box, Arr.elem]; omega

theorem num_token {r q : Nat} (hr : r < M k) {Y q1 q0 : Nat} (e : r = Y + q1) (hq : q = 128 * j + q0) : tileNum k d .tokens (128 * j) Y 0 q1 q0 = token k d r q := by
  subst e hq
  unfold tileNum token byte Arr.at
  simp only [Arr.wide, Arr.lines, Arr.elem, hr, true_and, and_true]
  by_cases h : 128 * j + q0 < K k
  · simp only [h, ↓reduceIte, show Arr.tokens.addr k + (1 * (K k * (Y + q1) + (128 * j + q0)) + 0) = Arr.tokens.addr k + K k * (Y + q1) + (128 * j + q0) by omega]
    generalize Option.map _ _ = z; rcases z with _ | (_ | _) <;> rfl
  · simp only [h, ↓reduceIte, Option.map_none]
theorem num_weight {r q : Nat} (hr : r < N k) {Y q1 q0 : Nat} (e : r = Y + q1) (hq : q = 128 * j + q0) : tileNum k d .weight (128 * j) Y 0 q1 q0 = weight k d r q := by
  subst e hq
  unfold tileNum weight byte Arr.at
  simp only [Arr.wide, Arr.lines, Arr.elem, hr, true_and, and_true]
  by_cases h : 128 * j + q0 < K k
  · simp only [h, ↓reduceIte, show Arr.weight.addr k + (1 * (K k * (Y + q1) + (128 * j + q0)) + 0) = Arr.weight.addr k + K k * (Y + q1) + (128 * j + q0) by omega]
    generalize Option.map _ _ = z; rcases z with _ | (_ | _) <;> rfl
  · simp only [h, ↓reduceIte, Option.map_none]

/-- **What a filling leaves in a stage**: among a block's rows a token, among its columns a weight. -/
theorem fill_leaves (R : W.Right) (F : Stg.Fills W c p (v * steps k + j) w) (hj : j < steps k) (hc : c < k.nctas) (hp : 33792 ≤ p) :
    (∀ r < 128, ∀ q < 128, p = rowsAt ((v * steps k + j) % 8) + Arr.tokens.spot r q 0 → ownRow k c (W.ans (bl k c 0)) v + r < M k → Leaves W w (sm c p) (token k d (ownRow k c (W.ans (bl k c 0)) v + r) (128 * j + q))) ∧
    ∀ r < 64, ∀ q < 128, p = colsAt ((v * steps k + j) % 8) + Arr.weight.spot r q 0 → firstCol k c (W.ans (bl k c 0)) v + 64 * (rk k c % 2) + r < N k → Leaves W w (sm c p) (weight k d (firstCol k c (W.ans (bl k c 0)) v + 64 * (rk k c % 2) + r) (128 * j + q)) := by
  have hw := F.data.2.1
  obtain @⟨t, i, u, x, i0, ds, o, o', A, X, Y, Z, b, D, hx, hg, hu, -, hcb, he, -, hl, hf⟩ := F
  obtain ⟨-, hpo⟩ := (sm_mem.1 (hf _ hl))
  have hl : W.H.In w (sm c p) := by simpa [Exec.In, Exec.fp, he] using hl
  have hwl : wp t < 8 ∧ ln t < 32 := ⟨W.set.wp_lt t, ln_lt t⟩
  have hat := Stg.at_acts hwl.1 hwl.2 (R.mem D).1
  unfold Stg.At at hat; rw [hx] at hat
  obtain ⟨-, v', hv', j', hj', hm⟩ := hat
  obtain ⟨h1, h2, -, -, ho', -⟩ := Stg.load_at hm hx
  obtain ⟨rfl, rfl⟩ : v' = v ∧ j' = j := by
    unfold Entry.g at hg; rw [h1, h2, Nat.add_sub_cancel, Nat.add_sub_cancel] at hg
    exact step_inj hj' hj hg
  obtain ⟨rfl, rfl, htile⟩ := tile_at hm hx
  have hreal := R.real D h1 hv'
  have hrk := W.set.rk_lt t.1
  generalize hs : (v' * steps k + j') % 8 = s at *
  have hs8 : s < 8 := hs ▸ Nat.mod_lt _ (by decide)
  have hob : 33792 ≤ o ∧ o' + 8 ≤ 33792 := by
    subst ho'; unfold fullAt
    rcases htile with ⟨-, -, ⟨rfl, -⟩ | ⟨-, rfl, -⟩⟩ | ⟨-, -, rfl, -⟩ <;> simp only [rowsAt, colsAt] <;> omega
  have hval := load_leaves R D hx hob.2 he hp hl
  have hrt := List.mem_of_getElem? hu
  have hrt4 := W.set.rk_lt c
  have hbl : bl k c 0 = bl k t.1 0 := by rw [← hcb]; exact W.set.bl_bl t.1.isLt hrt4 (by decide)
  rw [show World.clu t = bl k c 0 from hbl.symm] at hval hreal htile
  generalize hrc : rk k c = rt at *
  obtain ⟨D', A', hsq⟩ := square_at W.set t.1.isLt hreal
  obtain ⟨-, -, own', col'⟩ := hsq c hc hbl
  obtain ⟨hz, row, -, col⟩ := hsq t.1 t.1.isLt rfl
  rw [hz] at hval
  rw [own', col', hrc]; rw [row, col] at htile
  have rows (hA : A = .tokens) : o = rowsAt s ∧ Y = 256 * D' + 128 * (rt % 2) ∨ o = rowsAt s + 8192 ∧ Y = 256 * D' + 128 * (rt % 2) + 64 := by
    rcases htile with ⟨-, rfl, h⟩ | ⟨rfl, -⟩
    swap; · cases hA
    unfold rowTo at hrt
    generalize rk k t.1 = r0 at *
    interval_cases r0 <;> simp at hrt h <;> [skip; rcases hrt with rfl | rfl; skip; rcases hrt with rfl | rfl] <;> omega
  constructor
  · intro r hr q hq e hM
    have hA : A = .tokens := by
      rcases htile with h | ⟨-, -, rfl, -⟩
      · exact h.1
      · have : Arr.tokens.spot r q 0 < 16384 := by
          rcases Nat.lt_or_ge r 64 with h | h
          · have := spot_lt (.inl rfl) h hq; omega
          · have := spot_lt (.inl rfl) (show r - 64 < 64 by omega) hq
            have := spot_half (q1 := r - 64) (q0 := q); rw [show 64 + (r - 64) = r by omega] at this; omega
        unfold rowsAt at e; unfold colsAt at hpo; omega
    have hr' := rows hA
    subst hA
    rcases Nat.lt_or_ge r 64 with h | h
    · have := spot_lt (.inl rfl) h hq
      obtain ⟨rfl, rfl⟩ : o = rowsAt s ∧ Y = 256 * D' + 128 * (rt % 2) := by omega
      rw [← num_token hM rfl rfl]; exact hval r h q hq e
    · have h1 := spot_half (q1 := r - 64) (q0 := q)
      rw [show 64 + (r - 64) = r by omega] at h1
      obtain ⟨rfl, rfl⟩ : o = rowsAt s + 8192 ∧ Y = 256 * D' + 128 * (rt % 2) + 64 := by omega
      rw [← num_token (Y := 256 * D' + 128 * (rt % 2) + 64) (q1 := r - 64) hM (by omega) rfl]; exact hval (r - 64) (by omega) q hq (by omega)
  · intro r hr q hq e hN
    obtain ⟨rfl, rfl, rfl, rfl⟩ : A = .weight ∧ ds = [mate (rk k t.1)] ∧ o = colsAt s ∧ Y = 256 * A' + 128 * (rk k t.1 / 2) + if rk k t.1 % 2 = 0 then 64 else 0 := by
      rcases htile with ⟨rfl, -⟩ | h
      · have := rows rfl; unfold colsAt at e; unfold rowsAt at this; omega
      · exact h
    have hm : 128 * (rk k t.1 / 2) + (if rk k t.1 % 2 = 0 then 64 else 0) = 128 * (rt / 2) + 64 * (rt % 2) := by
      obtain rfl := List.mem_singleton.1 hrt; unfold mate; by_cases h : rk k t.1 % 2 = 0 <;> simp only [h, ↓reduceIte] <;> omega
    have := num_weight (d := d) (j := j') (q1 := r) (q0 := q) (Y := 256 * A' + 128 * (rk k t.1 / 2) + if rk k t.1 % 2 = 0 then 64 else 0) hN (by omega) rfl
    rw [← this]; exact hval r hr q hq e

end Lachesis.Gemm.Sums
