import Kernels.MegaMoeEightGpus.DataFillW
import Kernels.MegaMoeEightGpus.PutA

/-! # The matrices' tiles, byte by byte -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C}
namespace World

theorem st_flat {c o : Nat} (h : o % 1024 = 0) : adr c o % 1024 = 0 := by rw [adr_def]; omega

section
variable {c c' g n q s e b' : Nat} {own second : Bool} {w i0 : W.E} {t : Thread k} {i : Nat} {b : Access Loc W.E .unit}

/-- **A matrix's tile**: byte `z` of row `R` in the stage is the task's. -/
theorem weight_from (S : Sums W) (TA : ToldAll W) (F : Fills W c 5 g w t i i0 b) (hg : g = begins W c n + q) (hq : q < lenAt W c n) (hc : ld c' = ld c) (T : W.Tasked c' n (kindOf own second) b' s) (he : W.Posted c' n 1 e) {u R z : Nat} (hR : R < 128) (hz : z < 128) (hz' : own = false → z % 16 < 8)
    (hu : (W.H.fp w)[u]? = some (sm k c (120832 + 16384 * (g % 6) + swung R z))) :
    ∃ x, W.Carries w i0 u ((matOf own second).addr k.g + x) ∧ x < (matOf own second).size k.rows ∧ x = (if own then (128 * (2 * s + c % 2) + R) * wideOf second + (128 * q + z) else (e * highOf second + (128 * (2 * s + c % 2) + R)) * (wideOf second / 2) + (64 * q + (8 * (z / 16) + z % 16))) := by
  have hi := ev_lt F.issue
  have hp := past_of F.issue
  obtain ⟨⟨p, δ, four⟩, hx, hpx⟩ := put5 _ F.line rfl
  simp only at hpx; subst hpx
  obtain ⟨q', hq', hδ, h1, h2, h3, h4, h5⟩ := fill_turn F (List.mem_append_left _ hx) hg hq
  obtain ⟨v0, v1, v3, v6, v7, hs, hex, hm, -, hlen, l, l1, l2⟩ := lb_holds S h3 hi hp ⟨h4, h5⟩ h2 (hc.trans (by rw [F.cta])) T he
  have hrk : rk t = c % 2 := by unfold rk; rw [F.cta]
  rw [F.cta] at hlen
  have hfour : four = !own := by
    have := (fills_at _ (List.mem_append_left _ hx)).2.2.2
    rw [l1] at this; cases this
    cases four <;> cases own <;> cases second <;> first | rfl | simp [kindOf] at l2
  subst hfour
  obtain ⟨dst, src, bs, mb0, vs, cs, m, ps, pp, c1, c2, c3, c4, c5, c6, c7, c8⟩ := filled TA F hu
  have hok := List.all_eq_true.1 w_ok _ hx
  have hsm := List.all_eq_true.1 src_maps.1 _ hx
  unfold wOk at hok
  simp only [c1] at hok hsm
  split at hok
  swap
  · cases hok
  rename_i heq
  cases heq
  simp only [Bool.and_eq_true, Bool.not_not] at hok
  obtain ⟨⟨⟨k0, k1⟩, k2⟩, k3⟩ := hok
  have hr2 := rk_lt t
  have hwide : wideOf second = 7168 ∨ wideOf second = 3072 := by cases second <;> simp [wideOf]
  have hhigh : highOf second = 6144 ∨ highOf second = 7168 := by cases second <;> simp [highOf]
  obtain ⟨cs, rfl, e1⟩ := coords c3 (stepOp_val k0 hi rfl h1 (by omega)) (by omega)
  obtain ⟨cs, rfl, e2⟩ := coords e1 (rowOp_val k1 hi hp rfl (by omega) v3 v6 hs) (lt_of_le_of_lt (Nat.mod_le _ _) (by omega))
  obtain ⟨cs, rfl, e3⟩ := coords e2 (rowOp_val k2 hi hp rfl (by omega) v3 v6 hs) (lt_of_le_of_lt (Nat.div_le_self _ _) (by omega))
  have hexp : (if own then 0 else e) < 48 := by cases own <;> simp [manyOf] at hex ⊢; omega
  obtain ⟨cs, rfl, e4⟩ := coords e3 (expertOp_val k3 hi rfl v1) (by omega)
  cases e4
  obtain rfl := src_val hi (by simpa using hsm) hm (by cases own <;> cases second <;> decide) c2
  have hM := (map_is own second).2.2.1 c4
  subst hM
  -- its tile
  generalize hX : 256 * s + 128 * rk t = X at *
  have hX1 : X = 128 * (2 * s + c % 2) := by rw [← hX, hrk]; ring
  have hhalf : X % (highOf second / 2) + 128 ≤ highOf second / 2 ∧ X / (highOf second / 2) < 2 := by rcases hhigh with h | h <;> rw [h] at hs ⊢ <;> omega
  have hsh : adr c (stOff 5 (g % 6)) % 1024 = 0 := st_flat (by change (120832 + 16384 * (g % 6)) % 1024 = 0; omega)
  have hpp : pp.2 = adr c (stOff 5 (g % 6)) + swung R z := by rw [c7, adr_add]; rfl
  have hqw : 128 * q + 128 ≤ wideOf second := by omega
  rw [show 128 * (4 * q' + δ) = 128 * q by omega] at c5
  rw [← hX1]
  cases own
  · have hz' := hz' rfl
    have h6 := expert_tile (z := z / 16) (b := z % 16) (e := e) c5 c6 hsh (by omega) hz' (by rw [hpp]; congr 2; omega) hqw (by omega) hhalf.1 hhalf.2 (by simpa [manyOf] using hex)
    refine ⟨_, c8 _ h6, ?_, rfl⟩
    have he48 : e < 48 := by simpa [manyOf] using hex
    have h7 : e * highOf second + (X + R) + 1 ≤ 48 * highOf second := by
      have := Nat.mul_le_mul_right (highOf second) (show e + 1 ≤ 48 by omega)
      rw [Nat.add_mul, Nat.one_mul] at this; omega
    have h8 := Nat.mul_le_mul_right (wideOf second / 2) h7
    rw [Nat.add_mul, Nat.one_mul] at h8
    have hsz : (matOf false second).size k.rows = 48 * highOf second * (wideOf second / 2) := by cases second <;> rfl
    rw [hsz]; omega
  · have h6 := shared_tile c5 c6 hsh hz hpp hqw hhalf.1 hhalf.2
    refine ⟨(X + R) * wideOf second + (128 * q + z), by rw [Nat.mul_comm]; exact c8 _ h6, ?_, rfl⟩
    have h8 := Nat.mul_le_mul_right (wideOf second) (show X + R + 1 ≤ highOf second by omega)
    rw [Nat.add_mul, Nat.one_mul] at h8
    have hsz : (matOf true second).size k.rows = highOf second * wideOf second := by cases second <;> rfl
    rw [hsz]; omega

/-- **Its scales' tile**: byte `z` of the word for row `R` in the stage is the task's. -/
theorem wscale_from (S : Sums W) (TA : ToldAll W) (F : Fills W c 6 g w t i i0 b) (hg : g = begins W c n + q) (hq : q < lenAt W c n) (hc : ld c' = ld c) (T : W.Tasked c' n (kindOf own second) b' s) (he : W.Posted c' n 1 e) {u R z : Nat} (hR : R < 128) (hz : z < 4)
    (hu : (W.H.fp w)[u]? = some (sm k c (225280 + 512 * (g % 6) + 4 * MegaMoeEightGpus.turn R + z))) :
    ∃ x, W.Carries w i0 u ((matScaleOf own second).addr k.g + x) ∧ x < (matScaleOf own second).size k.rows ∧ x = 4 * (((if own then 0 else e) * (wideOf second / 128) + q) * highOf second + MegaMoeEightGpus.turn (128 * (2 * s + c % 2) + R)) + z := by
  have hi := ev_lt F.issue
  have hp := past_of F.issue
  obtain ⟨⟨p, δ, four⟩, hx, hpx⟩ := put6 _ F.line rfl
  simp only at hpx; subst hpx
  obtain ⟨q', hq', hδ, h1, h2, h3, h4, h5⟩ := fill_turn F (List.mem_append_right _ hx) hg hq
  obtain ⟨v0, v1, v3, v6, v7, hs, hex, -, hm, hlen, -⟩ := lb_holds S h3 hi hp ⟨h4, h5⟩ h2 (hc.trans (by rw [F.cta])) T he
  have hrk : rk t = c % 2 := by unfold rk; rw [F.cta]
  rw [F.cta] at hlen
  obtain ⟨dst, src, bs, mb0, vs, cs, m, ps, pp, c1, c2, c3, c4, c5, c6, c7, c8⟩ := filled TA F hu
  have hok := List.all_eq_true.1 wsc_ok _ hx
  have hsm := List.all_eq_true.1 src_maps.2 _ hx
  unfold wscOk at hok
  simp only [c1] at hok hsm
  split at hok
  swap
  · cases hok
  rename_i heq
  cases heq
  simp only [Bool.and_eq_true] at hok
  obtain ⟨k0, k1⟩ := hok
  have hr2 := rk_lt t
  have hwide : wideOf second = 7168 ∨ wideOf second = 3072 := by cases second <;> simp [wideOf]
  have hhigh : highOf second = 6144 ∨ highOf second = 7168 := by cases second <;> simp [highOf]
  have he48 : e < 48 := by cases own <;> simp [manyOf] at hex <;> omega
  have hcol : (if kindOf own second < 3 then wideOf second / 128 * e else 0) = (if own then 0 else e) * (wideOf second / 128) := by cases own <;> cases second <;> simp [kindOf, Nat.mul_comm]
  have hmany : ((if own then 0 else e) + 1) * (wideOf second / 128) ≤ wideOf second / 128 * manyOf own := by
    rw [Nat.mul_comm]; refine Nat.mul_le_mul_left _ ?_
    cases own <;> simp [manyOf] at hex ⊢; omega
  rw [Nat.add_mul, Nat.one_mul] at hmany
  obtain ⟨cs, rfl, e1⟩ := coords c3 (rowOp_val k0 hi hp rfl (by omega) v3 v6 hs) (by omega)
  obtain ⟨cs, rfl, e2⟩ := coords e1 (colOp_val k1 hi rfl v0 v1 v7 h1 he48 (by omega)) (by
    rw [hcol]
    have : wideOf second / 128 * manyOf own ≤ 56 * 48 := Nat.mul_le_mul (by omega) (by cases own <;> decide)
    omega)
  cases e2
  obtain rfl := src_val hi (by simpa using hsm) hm (by cases own <;> cases second <;> decide) c2
  have hM := (map_is own second).2.2.2.1 c4
  subst hM
  generalize hX : 256 * s + 128 * rk t = X at *
  have hX1 : X = 128 * (2 * s + c % 2) := by rw [← hX, hrk]; ring
  have hpp : pp.2 = adr c (stOff 6 (g % 6)) + (4 * MegaMoeEightGpus.turn R + z) := by
    rw [c7, adr_add]; congr 1; change 225280 + 512 * (g % 6) + 4 * MegaMoeEightGpus.turn R + z = 225280 + 512 * (g % 6) + (4 * MegaMoeEightGpus.turn R + z); omega
  rw [show 4 * q' + δ = q by omega, hcol] at c5
  obtain ⟨-, h6⟩ := scale_tile c5 (.inl rfl) c6 hz hpp (by omega) (by omega)
  rw [← hX1, turn_add (by omega) hR]
  have e3 : ∀ x, 4 * (highOf second * (q + x) + (X + MegaMoeEightGpus.turn R)) + z = 4 * ((x + q) * highOf second + (X + MegaMoeEightGpus.turn R)) + z := fun x => by ring
  rw [e3] at h6
  refine ⟨_, c8 _ h6, ?_, rfl⟩
  have hT := turn_low hR
  have h7 := Nat.mul_le_mul_right (highOf second) (show (if own then 0 else e) * (wideOf second / 128) + q + 1 ≤ wideOf second / 128 * manyOf own by omega)
  rw [Nat.add_mul, Nat.one_mul] at h7
  have hsz : (matScaleOf own second).size k.rows = 4 * (wideOf second / 128 * manyOf own * highOf second) := by cases own <;> cases second <;> rfl
  rw [hsz]; omega
end
end World
end Lachesis.MegaMoeEightGpus
