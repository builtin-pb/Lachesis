import Kernels.MegaMoe.FillD
import Kernels.MegaMoe.PoolU

/-! # The matrices' tiles -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World

set_option maxRecDepth 100000

theorem put5 : ∀ x ∈ putCp, x.2 = 5 → ∃ y ∈ wL, y.1 = x.1 := by decide
theorem put6 : ∀ x ∈ putCp, x.2 = 6 → ∃ y ∈ wscL, y.1 = x.1 := by decide

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C} {N : Nat → Nat}
namespace World

/-- **Byte `u` that copy `w` writes is the one that it has read at address `a`** of the device's memory. -/
def Brings (W : World k d C) (w : W.E) (u a : Nat) : Prop := ∃ (i0 q i1 : W.E) (b : Access Loc W.E .unit) (ls : List Loc) (v : Val) (l : Loc), W.H.ev w = .unit i0 b ∧ b.op = .copy q ∧ W.H.ev q = .unit i1 ⟨ls, .read .weak (.feed .src) v⟩ ∧ (W.H.fp q)[u]? = some l ∧ k.allocLoc 1 a = some l

/-- What an operand of the loader's is: one of its rows, or of its columns. -/
theorem rowOp_val {p : Nat} {c : Src Nat} {f : Nat → Nat → Nat → Nat} (ok : rowOp p c f = true) {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hpc : W.pc t i = p) (h24 : 24 ≤ p) {s n : Nat} (h2 : W.ρ t i (ans 1688 3) = s) (h3 : W.ρ t i (ans 1689 0) = n) (hn : n = 4096 ∧ s < 16 ∨ n = 2048 ∧ s < 8) :
    (W.st t i).val (env k d t) c = some (f (rk t) s n) := by
  unfold rowOp at ok
  obtain ⟨tm, h6, h7⟩ := (Option.any_eq_true _ _).1 ok
  rw [Bool.and_eq_true] at h7
  have N0 := W.nx (List.getElem?_eq_getElem hi)
  rw [rd_ok N0.win N0.lt32 N0.on.2 (show rd (bankAt (W.st t i).pc) c = some tm by rw [show (W.st t i).pc = p from hpc]; exact h6)]
  have h8 : tm.eval (W.ρ t i) = tm.eval (lbσ (rk t) 0 s n 0) := uses_eval (fun u hu => by
    have h0 : W.ρ t i 0 = rk t := (fit hi.le hp (by rw [hpc]; exact h24)).1.base 0 rfl
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl
    · rw [h0]; rfl
    · rw [h2]; rfl
    · rw [h3]; rfl) h7.1
  rw [h8]
  have h9 := List.all_eq_true.1 h7.2 (rk t) (List.mem_range.2 (rk_lt t))
  have key : ∀ S, (n, S) ∈ [(4096, 16), (2048, 8)] → s < S → tm.eval (lbσ (rk t) 0 s n 0) = f (rk t) s n := fun S hS hs => Nat.beq_eq.mp (List.all_eq_true.1 (List.all_eq_true.1 h9 (n, S) hS) s (List.mem_range.2 hs))
  rcases hn with ⟨rfl, hs⟩ | ⟨rfl, hs⟩
  · rw [key 16 (by decide) hs]
  · rw [key 8 (by decide) hs]
theorem colOp_val {p : Nat} {c : Src Nat} {f : Nat → Nat → Nat} (ok : colOp p c f = true) {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hpc : W.pc t i = p) {e q : Nat} (h1 : W.ρ t i (ans 1688 1) = e) (h4 : W.ρ t i (ans 1689 1) = 2048) (h5 : W.ρ t i 128417 = q) (he : e < 16) (hq : q ∈ [0, 4, 8, 12]) :
    (W.st t i).val (env k d t) c = some (f e q) := by
  unfold colOp at ok
  obtain ⟨tm, h6, h7⟩ := (Option.any_eq_true _ _).1 ok
  rw [Bool.and_eq_true] at h7
  have N0 := W.nx (List.getElem?_eq_getElem hi)
  rw [rd_ok N0.win N0.lt32 N0.on.2 (show rd (bankAt (W.st t i).pc) c = some tm by rw [show (W.st t i).pc = p from hpc]; exact h6)]
  have h8 : tm.eval (W.ρ t i) = tm.eval (lbσ 0 e 0 0 q) := uses_eval (fun u hu => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl
    · rw [h1]; rfl
    · rw [h4]; rfl
    · rw [h5]; rfl) h7.1
  rw [h8, Nat.beq_eq.mp (List.all_eq_true.1 (List.all_eq_true.1 h7.2 q hq) e (List.mem_range.2 he))]

/-- The number that names a copy's map. -/
theorem src_val {t : Thread k} {i v x vs : Nat} {src : Src Nat} (hi : i < (W.runs t).length) (hm : mapv (W.pc t i) src = some v) (hv : W.ρ t i v = x) (hx : x < 2 ^ 24) (hs : (W.st t i).val (env k d t) src = some vs) : vs = 2 ^ 42 + x := by
  obtain ⟨tm, h1, h2⟩ := Option.bind_eq_some_iff.1 hm
  have N0 := W.nx (List.getElem?_eq_getElem hi)
  rw [rd_ok N0.win N0.lt32 N0.on.2 h1] at hs
  rw [← Option.some.inj hs, (mapT_ok h2 _).2 (by rw [hv]; exact hx), hv]

/-- Coordinates, one by one. -/
theorem coords {e : Env Nat Loc} {s : State} {c : Src Nat} {cs : List (Src Nat)} {x : Nat} {zs : List Int} (h : (c :: cs).mapM (fun a => (s.val e a).map (toInt 32)) = some zs) (hc : s.val e c = some x) (hx : x < 2 ^ 31) : ∃ zs', zs = (x : Int) :: zs' ∧ cs.mapM (fun a => (s.val e a).map (toInt 32)) = some zs' := by
  rw [List.mapM_cons, hc] at h
  obtain ⟨y, h1, h⟩ := bind_iff.1 h
  obtain ⟨ys, h2, h⟩ := bind_iff.1 h
  cases h
  simp only [Option.map_some, Option.some.injEq] at h1
  exact ⟨ys, by rw [← h1, toInt_low hx], h2⟩

theorem st_flat {c o : Nat} (h : o % 1024 = 0) : adr c o % 1024 = 0 := by rw [adr_def]; omega

section
variable {c c' g kd e s : Nat} {w i0 : W.E} {t : Thread k} {i : Nat} {b : Access Loc W.E .unit}

/-- **A matrix's tile**: byte `z` of row `R` in the stage is the task's. -/
theorem weight_from (TN : Totals W N) (F : Fills W c 5 g w t i i0 b) (hc : ld c' = ld c) (hk : Posted W c' (g / 16) 0 kd) (h0 : kd ≠ 0) (he : Posted W c' (g / 16) 1 e) (hs : Posted W c' (g / 16) 3 s) {u R z : Nat} (hR : R < 128) (hz : z < 128) (hu : (W.H.fp w)[u]? = some (sm c (114688 + 16384 * (g % 5) + swung R z))) :
    ∃ a, W.Brings w u a ∧ entry k d C (if kd = 1 then Arr.first.addr k else Arr.second.addr k) (if kd = 1 then 4096 else 2048) e (128 * (2 * s + c % 2) + R) (128 * (g % 16) + z) = byte k d a ∧ ∃ y ∈ Host, ∃ x < y.size k, a = y.addr k + x := by
  have hi := ev_lt F.issue
  have hp := past_of F.issue
  obtain ⟨⟨p, δ⟩, hx, hpx⟩ := put5 _ F.line rfl
  simp only at hpx; subst hpx
  obtain ⟨q, hq, hδ, h1, h2, h3, hw, hin⟩ := fill_turn F (List.mem_append_left _ hx)
  -- the task, as the loader has it
  obtain ⟨n', u0, iu0, e1, e2⟩ := lb_word (p := 1688) (j := 0) (.head _) (by decide) hw hi hp (by
    simp only [within, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq] at hin ⊢; omega)
  obtain rfl : n' = g / 16 := by omega
  have hld : ld c' = ld t.1 := by rw [hc, F.cta]
  have hk' : Posted W t.1 (g / 16) 0 kd := by have := post_pair hk ⟨u0, iu0, e2⟩ hld; rw [this]; exact ⟨u0, iu0, e2⟩
  obtain ⟨e', s', p1, p3, v1, v3, v7, he16, hkind⟩ := lb_task TN hw hi hp hin h3 hk' h0
  obtain rfl := post_pair he p1 hld
  obtain rfl := post_pair hs p3 hld
  have hrk : rk t = c % 2 := by unfold rk; rw [F.cta]
  obtain ⟨n, A, hnA, hn, hm⟩ : ∃ n A, (kd = 1 ∧ n = 4096 ∧ A = Arr.first ∨ kd = 2 ∧ n = 2048 ∧ A = Arr.second) ∧ (W.ρ t i (ans 1689 0) = n ∧ (n = 4096 ∧ s < 16 ∨ n = 2048 ∧ s < 8)) ∧ ∃ x, W.ρ t i 127392 = x ∧ x < 2 ^ 24 ∧ ∀ m, (2 ^ 42 + x, m) ∈ placed C.halves (Arr.addr k) → m = matrixMap C.halves (A.addr k) n := by
    rcases hkind with ⟨a1, a2, a3, a4, -⟩ | ⟨a1, a2, a3, a4, -⟩
    · exact ⟨4096, .first, .inl ⟨a1, rfl, rfl⟩, ⟨a2, .inl ⟨rfl, a3⟩⟩, _, a4, by decide, fun m hm => (map_is hm).2.2.2.2.1 rfl⟩
    · exact ⟨2048, .second, .inr ⟨a1, rfl, rfl⟩, ⟨a2, .inr ⟨rfl, a3⟩⟩, _, a4, by decide, fun m hm => (map_is hm).2.2.2.2.2.1 rfl⟩
  obtain ⟨x, hx1, hx2, hm⟩ := hm
  -- the copy
  have ho : 114688 + 16384 * (g % 5) + swung R z < 205568 := by have := swung_lt (R := R) hz; omega
  obtain ⟨dst, src, bs, mb0, vs, cs, m, ps, pp, c1, c2, c3, c4, c5, c6, c7, c8⟩ := copied TN F hu ho
  have hok := List.all_eq_true.1 w_ok _ hx
  have hsm := List.all_eq_true.1 src_maps.1 _ hx
  unfold wOk at hok
  simp only [c1] at hok hsm
  split at hok
  swap
  · cases hok
  rename_i heq
  cases heq
  simp only [Bool.and_eq_true] at hok
  obtain ⟨⟨⟨k0, k1⟩, k2⟩, k3⟩ := hok
  have h24 : 24 ≤ W.pc t i := (by decide : ∀ x ∈ wL, 24 ≤ x.1) _ hx
  have rv := fun {c f} (ok : rowOp (W.pc t i) c f = true) => rowOp_val ok hi hp rfl h24 v3 hn.1 hn.2
  have cv := fun {c f} (ok : colOp (W.pc t i) c f = true) => colOp_val ok hi rfl v1 v7 h1 he16 hq
  have hq12 : q ≤ 12 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; omega
  have hr2 := rk_lt t
  have hn2 : n = 4096 ∨ n = 2048 := by omega
  obtain ⟨cs, rfl, e1⟩ := coords c3 (cv k0) (by omega)
  obtain ⟨cs, rfl, e2⟩ := coords e1 (rv k1) (by rcases hn2 with rfl | rfl <;> omega)
  obtain ⟨cs, rfl, e3⟩ := coords e2 (rv k2) (by rcases hn2 with rfl | rfl <;> omega)
  obtain ⟨cs, rfl, e4⟩ := coords e3 (cv k3) (by omega)
  cases e4
  obtain rfl := src_val hi (by simpa using hsm) hx1 hx2 c2
  obtain rfl := hm _ c4
  -- its tile
  generalize hX : 256 * s + 128 * rk t = X at *
  have hX1 : X = 128 * (2 * s + c % 2) := by rw [← hX, hrk]; ring
  have hXn : X < n := by omega
  have hhalf : X % (n / 2) + 128 ≤ n / 2 ∧ X / (n / 2) < 2 := by rcases hn2 with rfl | rfl <;> omega
  obtain ⟨x0, x1, y0, y1, b0, b1, b2, b3⟩ := tile_mem4 (tights _ _ _ c4) (a0 := ⟨2048, 1, 128, 1⟩) (a1 := ⟨n / 2, 2048, 128, 1⟩) (a2 := ⟨2, (strides C.halves n).1, 1, 1⟩) (a3 := ⟨16, (strides C.halves n).2, 1, 1⟩) rfl rfl rfl ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ rfl c5 c6
    (by change 128 * (q + δ) + 128 ≤ 2048; omega) (by change X % (n / 2) + 128 ≤ n / 2; exact hhalf.1) hhalf.2 he16
  have b1 : b0 < 1 := b1
  obtain rfl : b0 = 0 := by omega
  have x1 : x0 < 128 := x1
  have y1 : y0 < 128 := y1
  have hst : stOff 5 (g % 5) = 114688 + 16384 * (g % 5) := rfl
  -- which of its bytes
  have hyx : y0 = R ∧ x0 = z := by
    have hfl : adr c (stOff 5 (g % 5)) % 1024 = 0 := st_flat (by rw [hst]; omega)
    have hb : swz (matrixMap C.halves (A.addr k) n) (adr c (stOff 5 (g % 5)) + ((y0 * 128 + x0) * 1 + 0)) = swz (matrixMap C.halves (A.addr k) n) (adr c (stOff 5 (g % 5)) + (128 * R + z)) := by
      rw [swz_swung ⟨rfl, rfl⟩ hfl hz, ← b2, c7, hst, adr_def, adr_def]; omega
    have := swz_back ⟨by change 128 / 16 * 16 ≤ 128; decide, by change 0 < 128 / 16; decide⟩ hb
    omega
  obtain ⟨rfl, rfl⟩ := hyx
  obtain ⟨qe, i1, ls, v, l, d1, d2, d3, d4⟩ := c8 _ b3
  refine ⟨_, ⟨_, qe, i1, _, ls, v, l, F.ev, d1, d2, d3, d4⟩, ?_, ?_⟩
  · have e1 : (if kd = 1 then Arr.first.addr k else Arr.second.addr k) = A.addr k ∧ (if kd = 1 then 4096 else 2048) = n := by
      rcases hnA with ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩ <;> subst a1 a2 a3 <;> exact ⟨rfl, rfl⟩
    rw [e1.1, e1.2, ← hX1, entry_at k d C hn2 (by omega) hR]
    congr 1
    change A.addr k + _ = A.addr k + ((128 * (q + δ) + x0) * 1 + ((X % (n / 2) + y0) * 2048 + (X / (n / 2) * (strides C.halves n).1 + e * (strides C.halves n).2))) + 0
    rw [h2]; omega
  · refine ⟨A, by rcases hnA with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ <;> simp [Host], (128 * (q + δ) + x0) * 1 + ((X % (n / 2) + y0) * 2048 + (X / (n / 2) * (strides C.halves n).1 + e * (strides C.halves n).2)), ?_, by
      change A.addr k + _ + 0 = _; rfl⟩
    have h5 : X / (n / 2) = 0 ∨ X / (n / 2) = 1 := Nat.le_one_iff_eq_zero_or_eq_one.1 (Nat.lt_succ_iff.1 hhalf.2)
    have hsz : A.size k = 16 * n * 2048 := by rcases hnA with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ <;> rfl
    rw [hsz]
    unfold strides
    rcases hn2 with rfl | rfl <;> rcases h5 with h5 | h5 <;> rw [h5] <;> split <;> simp only <;> omega
/-- **Its scales' tile**: byte `z` of the word for row `R` in the stage is the task's. -/
theorem wscale_from (TN : Totals W N) (F : Fills W c 6 g w t i i0 b) (hc : ld c' = ld c) (hk : Posted W c' (g / 16) 0 kd) (h0 : kd ≠ 0) (he : Posted W c' (g / 16) 1 e) (hs : Posted W c' (g / 16) 3 s) {u R z : Nat} (hR : R < 128) (hz : z < 4) (hu : (W.H.fp w)[u]? = some (sm c (201728 + 512 * (g % 5) + 4 * MegaMoe.turn R + z))) :
    ∃ a, W.Brings w u a ∧ entryScale k d (if kd = 1 then Arr.firstScale.addr k else Arr.secondScale.addr k) (if kd = 1 then 4096 else 2048) e (128 * (2 * s + c % 2) + R) (4 * (g % 16) + z) = byte k d a ∧ ∃ y ∈ Host, ∃ x < y.size k, a = y.addr k + x := by
  have hi := ev_lt F.issue
  have hp := past_of F.issue
  obtain ⟨⟨p, δ⟩, hx, hpx⟩ := put6 _ F.line rfl
  simp only at hpx; subst hpx
  obtain ⟨q, hq, hδ, h1, h2, h3, hw, hin⟩ := fill_turn F (List.mem_append_right _ hx)
  -- the task, as the loader has it
  obtain ⟨n', u0, iu0, e1, e2⟩ := lb_word (p := 1688) (j := 0) (.head _) (by decide) hw hi hp (by
    simp only [within, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq] at hin ⊢; omega)
  obtain rfl : n' = g / 16 := by omega
  have hld : ld c' = ld t.1 := by rw [hc, F.cta]
  have hk' : Posted W t.1 (g / 16) 0 kd := by have := post_pair hk ⟨u0, iu0, e2⟩ hld; rw [this]; exact ⟨u0, iu0, e2⟩
  obtain ⟨e', s', p1, p3, v1, v3, v7, he16, hkind⟩ := lb_task TN hw hi hp hin h3 hk' h0
  obtain rfl := post_pair he p1 hld
  obtain rfl := post_pair hs p3 hld
  have hrk : rk t = c % 2 := by unfold rk; rw [F.cta]
  obtain ⟨n, A, hnA, hn, hm⟩ : ∃ n A, (kd = 1 ∧ n = 4096 ∧ A = Arr.firstScale ∨ kd = 2 ∧ n = 2048 ∧ A = Arr.secondScale) ∧ (W.ρ t i (ans 1689 0) = n ∧ (n = 4096 ∧ s < 16 ∨ n = 2048 ∧ s < 8)) ∧ ∃ x, W.ρ t i 128160 = x ∧ x < 2 ^ 24 ∧ ∀ m, (2 ^ 42 + x, m) ∈ placed C.halves (Arr.addr k) → m = scaleMap (A.addr k) n 256 128 := by
    rcases hkind with ⟨a1, a2, a3, -, a4⟩ | ⟨a1, a2, a3, -, a4⟩
    · exact ⟨4096, .firstScale, .inl ⟨a1, rfl, rfl⟩, ⟨a2, .inl ⟨rfl, a3⟩⟩, _, a4, by decide, fun m hm => (map_is hm).2.2.2.2.2.2.1 rfl⟩
    · exact ⟨2048, .secondScale, .inr ⟨a1, rfl, rfl⟩, ⟨a2, .inr ⟨rfl, a3⟩⟩, _, a4, by decide, fun m hm => (map_is hm).2.2.2.2.2.2.2.1 rfl⟩
  obtain ⟨x, hx1, hx2, hm⟩ := hm
  -- the copy
  have hT := turn_low hR
  have ho : 201728 + 512 * (g % 5) + 4 * MegaMoe.turn R + z < 205568 := by omega
  obtain ⟨dst, src, bs, mb0, vs, cs, m, ps, pp, c1, c2, c3, c4, c5, c6, c7, c8⟩ := copied TN F hu ho
  have hok := List.all_eq_true.1 wsc_ok _ hx
  have hsm := List.all_eq_true.1 src_maps.2.1 _ hx
  unfold wscOk at hok
  simp only [c1] at hok hsm
  split at hok
  swap
  · cases hok
  rename_i heq
  cases heq
  simp only [Bool.and_eq_true] at hok
  obtain ⟨k0, k1⟩ := hok
  have h24 : 24 ≤ W.pc t i := (by decide : ∀ x ∈ wscL, 24 ≤ x.1) _ hx
  have rv := fun {c f} (ok : rowOp (W.pc t i) c f = true) => rowOp_val ok hi hp rfl h24 v3 hn.1 hn.2
  have cv := fun {c f} (ok : colOp (W.pc t i) c f = true) => colOp_val ok hi rfl v1 v7 h1 he16 hq
  have hq12 : q ≤ 12 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; omega
  have hr2 := rk_lt t
  have hn2 : n = 4096 ∨ n = 2048 := by omega
  obtain ⟨cs, rfl, e1⟩ := coords c3 (rv k0) (by omega)
  obtain ⟨cs, rfl, e2⟩ := coords e1 (cv k1) (by omega)
  cases e2
  obtain rfl := src_val hi (by simpa using hsm) hx1 hx2 c2
  obtain rfl := hm _ c4
  -- its tile
  generalize hX : 256 * s + 128 * rk t = X at *
  have hX1 : X = 128 * (2 * s + c % 2) := by rw [← hX, hrk]; ring
  have hXn : X < n := by omega
  have hX2 : X + 128 ≤ n := by omega
  have hz4 : 4 * n = 4 * n := rfl
  obtain ⟨x0, x1, y0, y1, b0, b1, b2, b3⟩ := tile_mem2 (tights _ _ _ c4) (a0 := ⟨n, 4, 128, 1⟩) (a1 := ⟨256, 4 * n, 1, 1⟩) rfl rfl rfl rfl c5 c6 hX2 (by change q + δ + 16 * e + 1 ≤ 256; omega)
  have b1 : b0 < 4 := b1
  have x1 : x0 < 128 := x1
  have y1 : y0 < 1 := y1
  obtain rfl : y0 = 0 := by omega
  have hst : stOff 6 (g % 5) = 201728 + 512 * (g % 5) := rfl
  have hyx : x0 = MegaMoe.turn R ∧ b0 = z := by
    rw [swz_flat ⟨rfl, rfl⟩, c7, hst, adr_def, adr_def] at b2
    have b2 : c % 2 * 2 ^ 24 + 1024 + (201728 + 512 * (g % 5) + 4 * MegaMoe.turn R + z) = c % 2 * 2 ^ 24 + 1024 + (201728 + 512 * (g % 5)) + ((0 * 128 + x0) * 4 + b0) := b2
    omega
  obtain ⟨rfl, rfl⟩ := hyx
  obtain ⟨qe, i1, ls, v, l, d1, d2, d3, d4⟩ := c8 _ b3
  have had : A.addr k + ((X + MegaMoe.turn R) * 4 + (q + δ + 16 * e + 0) * (4 * n)) + b0 = A.addr k + 4 * ((e * 16 + (q + δ)) * n + (X + MegaMoe.turn R)) + b0 := by ring
  refine ⟨_, ⟨_, qe, i1, _, ls, v, l, F.ev, d1, d2, d3, d4⟩, ?_, ?_⟩
  · have e1 : (if kd = 1 then Arr.firstScale.addr k else Arr.secondScale.addr k) = A.addr k ∧ (if kd = 1 then 4096 else 2048) = n := by
      rcases hnA with ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩ <;> subst a1 a2 a3 <;> exact ⟨rfl, rfl⟩
    rw [e1.1, e1.2, ← hX1]
    unfold entryScale
    rw [turn_add (by omega) hR, h2, show (4 * (q + δ) + b0) / 4 = q + δ by omega, show (4 * (q + δ) + b0) % 4 = b0 by omega]
    exact congrArg (byte k d) had.symm
  · refine ⟨A, by rcases hnA with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ <;> simp [Host], 4 * ((e * 16 + (q + δ)) * n + (X + MegaMoe.turn R)) + b0, ?_, by
      change A.addr k + ((X + MegaMoe.turn R) * 4 + (q + δ + 16 * e + 0) * (4 * n)) + b0 = _; rw [had]; omega⟩
    have hsz : A.size k = 1024 * n := by rcases hnA with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ <;> rfl
    have : (e * 16 + (q + δ) + 1) * n ≤ 256 * n := Nat.mul_le_mul_right n (by omega)
    rw [Nat.add_mul, Nat.one_mul] at this
    rw [hsz]; omega

end
end World
end Lachesis.MegaMoe
#print axioms Lachesis.MegaMoe.World.weight_from
#print axioms Lachesis.MegaMoe.World.wscale_from
