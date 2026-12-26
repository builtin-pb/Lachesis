import Kernels.MegaMoe.ProdH
import Kernels.MegaMoe.RestA

/-! # What the epilogue loads of the products -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World Numerics

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C} {N : Nat → Nat} {t : Thread k}

namespace World
/-- What one block of a pair is told, the other is told too, if it is told of work. -/
theorem told_both {c c' n x y r : Nat} (h5 : Posted W c n 5 r) (hr : r ≠ 0) (hx : x < 8) (h : Posted W c' n x y) (hc : ld c = ld c') : Posted W c n x y := by
  obtain ⟨u, iu, g1, g2, g3, g4, g5, g6, ⟨g7, -⟩ | ⟨-, g7⟩⟩ := h5
  swap
  · exact (hr g7).elim
  obtain ⟨tm, h8⟩ : ∃ tm, taskV[x]? = some tm := ⟨_, List.getElem?_eq_getElem (show x < taskV.length from hx)⟩
  have h9 : Posted W c n x (tm.eval (W.ρ u iu) % 2 ^ 32) := ⟨u, iu, g1, g2, g3, g4, g5, g6, .inl ⟨g7, tm, h8, rfl⟩⟩
  rwa [post_pair h9 h hc] at h9

/-- The block of rows in which a row was put is one of its expert's: no other expert is told for it. -/
theorem At.expert {p x c n kd s e : Nat} (A : W.At p x) (J : W.Job c n kd (p / 240) s) (hk : kd ≠ 0) (hE : Posted W c n 1 e) (h2 : ∃ q, Posted W c n 2 q) (h5 : ∃ r, Posted W c n 5 r) : e = C.expert x := by
  obtain ⟨R, f, e0, s0, hS, hR, he0, hs0, u, j, a, -, -, hex, -⟩ := A.listed
  obtain ⟨q, h2⟩ := h2
  obtain ⟨r, h5⟩ := h5
  obtain ⟨w1, w2, w3, -⟩ := post_words J.1 hk hE h2 J.2.1 h5
  have hN := (told_lanes W).each
  rw [blocks_sum k C w1.le] at w3
  have mono : ∀ {a b : Nat}, a ≤ b → sumTo (rowsOf C (rows k)) a ≤ sumTo (rowsOf C (rows k)) b := fun h => sumTo_mono _ h
  have cmono : ∀ {a b : Nat}, a ≤ b → cum (rowsOf C (rows k)) a ≤ cum (rowsOf C (rows k)) b := fun {a b} h => by
    induction b with
    | zero => rw [show a = 0 by omega]
    | succ b ih =>
      rcases Nat.lt_or_eq_of_le h with h | h
      · exact (ih (by omega)).trans (by rw [cum]; omega)
      · rw [h]
  have succ : ∀ {e : Nat}, e < 16 → sumTo (rowsOf C (rows k)) (e + 1) = sumTo (rowsOf C (rows k)) e + blk (rowsOf C (rows k) e) ∧ cum (rowsOf C (rows k)) (e + 1) = cum (rowsOf C (rows k)) e + rowsOf C (rows k) e := fun {e} he => by
    simp [sumTo, cum, nOf, he]
  obtain ⟨e1, h15, b1, b2, b3, -⟩ := hS
  obtain rfl : e1 = e0 := by
    have := succ he0
    rcases Nat.lt_trichotomy e1 e0 with h | h | h
    · have := cmono (show e1 + 1 ≤ e0 from h); omega
    · exact h
    · have := cmono (show e0 + 1 ≤ e1 from h); omega
  obtain ⟨s1, s2⟩ := succ he0
  have hpos : 0 < rowsOf C (rows k) e1 := by omega
  obtain ⟨c1, c2, c3⟩ := per_facts hpos (hN e1 he0)
  have hR' : R - cum (rowsOf C (rows k)) e1 = s0 := by omega
  rw [hR'] at b3
  have d1 : s0 / per (rowsOf C (rows k) e1) < blk (rowsOf C (rows k) e1) := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)
  have d2 : s0 % per (rowsOf C (rows k) e1) < 240 := lt_of_lt_of_le (Nat.mod_lt _ (by omega)) c2
  generalize s0 / per (rowsOf C (rows k) e1) = z at b3 d1
  have d3 : p / 240 = sumTo (rowsOf C (rows k)) e1 + z := by omega
  obtain ⟨t1, -⟩ := succ w1
  rw [hex]
  rcases Nat.lt_trichotomy e e1 with h | h | h
  · have := mono (show e + 1 ≤ e1 from h); omega
  · exact h
  · have := mono (show e1 + 1 ≤ e from h); omega

/-- **What a load gets**, of a product of kind `kd`, in the column of a row whose numbers and scales stand in the buffer. -/
theorem shown {p kd e : Nat} {ax sx : Nat → Nat} (hk : kd ≠ 0) (he : ∀ {c n s e' : Nat}, W.Job c n kd (p / 240) s → Posted W c n 1 e' → (∃ q, Posted W c n 2 q) → (∃ r, Posted W c n 5 r) → e' = e)
    (hnum : ∀ z < 2048, W.Wrote (MegaMoe.buf ((if kd = 1 then 192314112 else 246465792) + 2048 * p + z)) (ax z)) (hscale : ∀ c < 64, W.Wrote (MegaMoe.buf (scaleAt (if kd = 1 then 235567872 else 289719552) p c)) (sx c)) :
    Shows W kd p fun h => partSum (entry k d C (if kd = 1 then Arr.first.addr k else Arr.second.addr k) (if kd = 1 then 4096 else 2048) e h) (entryScale k d (if kd = 1 then Arr.firstScale.addr k else Arr.secondScale.addr k) (if kd = 1 then 4096 else 2048) e h) ax sx 64 := by
  intro r i0 t i j n s R y b h0 hr hw hn J hR hin v hv
  have TN := told_all_right W
  -- it is a load
  have hni : ¬W.H.IsInit r := by rintro ⟨l, x, h⟩; rw [hr] at h; cases h
  obtain ⟨v0, hr', h0', hpc, r0, hP, hr0, hy⟩ : ∃ v0, W.H.ev r = .unit i0 ⟨[.cell t.1 R (240 * (n % 2) + p % 240)], .read .weak (.feed .tmem) v0⟩ ∧ W.H.ev i0 = .own t (t, i) 0 (.issue .tcLd) ∧ W.pc t i ∈ tcL ∧ ∃ r0, Posted W t.1 n 5 r0 ∧ (1 ≤ r0 ∧ r0 ≤ 240) ∧ AccOf t.1 n (r16 r0) (.cell t.1 R (240 * (n % 2) + p % 240)) := by
    have same : ∀ {t' : Thread k} {i' : Nat} {i1 : W.E} {b' : Access Loc W.E .unit} {y' : Ev Loc}, W.H.ev r = .unit i1 b' → W.H.ev i1 = .own t' (t', i') 0 y' → t' = t ∧ i' = i := fun h1 h2 => by
      rw [hr] at h1; cases h1; rw [h0] at h2; cases h2; exact ⟨rfl, rfl⟩
    have hm2 : 240 * (n % 2) + p % 240 < 512 := by omega
    rcases cell_use TN hin hni hR hm2 with ⟨h⟩ | ⟨h⟩ | ⟨h, h1, -, -, h4, h5, h6, h7, -, -, h10⟩ | ⟨h, h1, h2⟩ | ⟨h, h1, h2⟩ | ⟨h, h1, h2⟩
    · rw [hr] at h; cases h
    · rw [hr] at h; cases h
    · rename_i t' i' n' r' kd' i1 v'
      obtain ⟨rfl, rfl⟩ := same h h1
      obtain rfl : n' = n := by omega
      rw [hr] at h
      obtain rfl : i0 = i1 := by cases h; rfl
      exact ⟨v', hr.trans h, h1, h4, r', h6, h7, h10⟩
    all_goals (exfalso; obtain ⟨rfl, -⟩ := same h h1; omega)
  have hrd : W.H.Reads r := by simp [Exec.Reads, Exec.acc?, hr', Op.reads]
  have hfp : W.H.fp r = [.cell t.1 R (240 * (n % 2) + p % 240)] := by simp only [Exec.fp, hr']
  refine ⟨0, by rw [hfp]; rfl, ?_⟩
  have from_ : ∀ {w' : W.E} {l : Loc}, W.H.rf w' l r → (∃ m, W.H.wv w' = .num m) ∧ (W.H.fp w')[r16 r0 * R + p % 240]? = some (.cell t.1 R (240 * (n % 2) + p % 240)) ∧ (W.H.wv w').part 32 (r16 r0 * R + p % 240) = some v := fun {w' l} hrf => by
    have hl := (W.ha.wf.rf_wf _ _ _ hrf).2.2.2
    rw [Exec.In, hfp] at hl
    obtain rfl := List.mem_singleton.1 hl
    obtain ⟨u, i', i1, b', m, g1, g2, g3, g4, g5, g6, g7, g8, g9⟩ := load_from TN hr' h0' rfl hw hpc hn hP hy hrf
    have hpu := past_of g6
    obtain ⟨hu6, huk⟩ := solo_role g2 hpu (List.mem_append_left _ (List.mem_append_left _ (by rw [g3]; decide)))
    obtain ⟨n', m1, m2, m3⟩ := take_rows TN g2 hpu (by rw [g3]; decide)
    obtain rfl : n' = n := by omega
    have hld : ld u.1 = u.1.val := by unfold rk at huk; unfold ld; omega
    have both : ∀ {x y : Nat}, x < 8 → Posted W t.1 n' x y → Posted W u.1 n' x y := fun hx h => told_both m2 (by omega) hx h (by rw [g1])
    have post : ∀ x < 8, ∃ y, Posted W u.1 n' x y := fun x hx => by
      obtain ⟨u', iu, k1, k2, k3, k4, k5, k6, ⟨k7, -⟩ | ⟨-, k7⟩⟩ := id m2
      · obtain ⟨tm, h8⟩ : ∃ tm, taskV[x]? = some tm := ⟨_, List.getElem?_eq_getElem (show x < taskV.length from hx)⟩
        exact ⟨_, u', iu, k1, k2, k3, k4, k5, k6, .inl ⟨k7, tm, h8, rfl⟩⟩
      · omega
    have Ju : W.Job u.1 n' kd (p / 240) s := ⟨both (by decide) J.1, both (by decide) J.2.1, both (by decide) J.2.2⟩
    obtain ⟨e', he'⟩ := post 1 (by decide)
    obtain rfl := he Ju he' (post 2 (by decide)) (post 5 (by decide))
    have hrk : rk t < 2 := rk_lt t
    have hct : ld u.1 + rk t = t.1.val := by rw [g1]; unfold ld rk; omega
    have hp240 : 240 * (p / 240) + p % 240 = p := Nat.div_add_mod p 240
    have T : W.Task u n' kd (p / 240) s e' r0 (p % 240) ax sx :=
      ⟨Ju, hk, he', both (by decide) hP, hr0.1, hr0.2, by obtain ⟨x, -, y, hy1, h9⟩ := hy; injection h9 with _ _ h9; omega, by rw [hp240]; exact hnum, by rw [hp240]; exact hscale⟩
    have := sums TN T hrk hR 63 (i := i') (δ := 1) (j := 3) (w := w') (S := v) (by rw [g3]; decide) g5 (by omega) g7 g6 g8 (x1 := R) (y1 := 240 * (n' % 2) + p % 240) (by rw [hct]; exact (g9 _).2 hy) (by
      exact hv)
    rwa [hct] at this
  obtain ⟨w, hrf⟩ := W.ha.wf.rf_total r _ hrd hin
  obtain ⟨-, o1, o2⟩ := from_ hrf
  have hb := cell_bits W t.1 R (240 * (n % 2) + p % 240)
  exact got (q := 0) hrd (fun w'' l hrf' => by obtain ⟨⟨m, hm⟩, -⟩ := from_ hrf'; rw [hm]; rfl) hrf o1 (by rw [hb]; exact o2) (by rw [hfp]; rfl)

/-- **The first product, as the epilogue loads it.** -/
theorem first_shown {p x : Nat} (A : W.At p x) (hnum : ∀ j < 2048, W.Wrote (MegaMoe.buf (192314112 + 2048 * p + j)) (byte k d (inBuffer k 155611392 + 2048 * x + j))) (hscale : ∀ c < 64, W.Wrote (MegaMoe.buf (scaleAt 235567872 p c)) (byte k d (inBuffer k 191000832 + 4 * (16 * x + c / 4) + c % 4))) : Shows W 1 p (firstSum k d C (C.expert x) x) :=
  shown (W := W) (kd := 1) (e := C.expert x) (by decide) (fun J h1 h2 h5 => A.expert J (by decide) h1 h2 h5) hnum hscale

/-- **The second product, as the epilogue loads it.** -/
theorem second_shown {p x : Nat} (A : W.At p x) {mid : Nat → List Nat × Nat} (M : Middle W p mid) : Shows W 2 p (secondSum k d C (C.expert x) mid) :=
  shown (W := W) (kd := 2) (e := C.expert x) (ax := fun j => (mid (j / 32)).1.getD (j % 32) 0) (sx := fun c => (mid c).2) (by decide) (fun J h1 h2 h5 => A.expert J (by decide) h1 h2 h5)
    (fun z hz => by have := (M (z / 32) (by omega)).2.1 (z % 32) (Nat.mod_lt _ (by decide)); rwa [show 32 * (z / 32) + z % 32 = z from Nat.div_add_mod z 32] at this) fun c hc => (M c hc).2.2
end World
end Lachesis.MegaMoe
#print axioms Lachesis.MegaMoe.World.first_shown
#print axioms Lachesis.MegaMoe.World.second_shown
