import Kernels.MegaMoeEightGpus.ProdH
import Kernels.MegaMoeEightGpus.DataSeat
import Kernels.MegaMoeEightGpus.CellsM

/-! # What the epilogue loads of the products -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World Numerics

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C} {t : Thread k} {own second : Bool}

namespace World
/-- What one block of a pair is told in a turn, the other is told too, if it is told of anything. -/
theorem told_both (S : Sums W) {c c' n x y r : Nat} (h5 : W.Posted c n 5 r) (hx : x < 8) (h : W.Posted c' n x y) (hc : ld c = ld c') : W.Posted c n x y := by
  obtain ⟨u, iu, g1, g2, g3, g4, g5, g6, T, _, g7, -⟩ := h5
  have h9 : W.Posted c n x _ := ⟨u, iu, g1, g2, g3, g4, g5, g6, T, _, g7, List.getElem?_eq_getElem (show x < T.length by rw [row_len g7]; exact hx), rfl⟩
  rwa [post_pair S h9 h hc] at h9
theorem told_any {c n r x : Nat} (h5 : W.Posted c n 5 r) (hx : x < 8) : ∃ y, W.Posted c n x y := by
  obtain ⟨u, iu, g1, g2, g3, g4, g5, g6, T, _, g7, -⟩ := h5
  exact ⟨_, u, iu, g1, g2, g3, g4, g5, g6, T, _, g7, List.getElem?_eq_getElem (show x < T.length by rw [row_len g7]; exact hx), rfl⟩

/-- The expert whose matrix a task takes: the shared one, or that whose block of rows the task's is. -/
theorem expert_is (S : Sums W) {c n b s e e' m r : Nat} (J : W.Tasked c n (kindOf own second) b s) (h1 : W.Posted c n 1 e') (h5 : W.Posted c n 5 r) (he : if own then e = 0 else m < Arith.blk (rowsFor k C e) ∧ b = blocksTo k C e + m) : e' = e := by
  obtain ⟨q, h2⟩ := told_any h5 (x := 2) (by decide)
  cases own with
  | true =>
    rw [ite_eq_left rfl] at he
    rw [he]; exact (post_shared S J.1 (by cases second <;> decide) h1 h2 J.2.1 h5).1
  | false =>
    rw [ite_eq_right (by decide)] at he
    obtain ⟨-, a2, a3, -⟩ := post_words S J.1 (by cases second <;> decide) h1 h2 J.2.1 h5
    obtain ⟨b1, b2⟩ := he
    unfold blocksTo at a3 b2
    have s1 := Arith.off_succ (N := rowsFor k C) e
    have s2 := Arith.off_succ (N := rowsFor k C) e'
    rcases Nat.lt_trichotomy e' e with h | h | h
    · have := Arith.off_mono (N := rowsFor k C) (show e' + 1 ≤ e from h); omega
    · exact h
    · have := Arith.off_mono (N := rowsFor k C) (show e + 1 ≤ e' from h); omega

/-- **What a load gets** of a product, in the column of a row whose numbers and scales stand in the buffer. -/
theorem shown (F : Finished W) {p e m : Nat} {ax sx : Nat → Nat} (he : if own then e = 0 else m < Arith.blk (rowsFor k C e) ∧ p / 192 = blocksTo k C e + m)
    (hnum : ∀ z < wideOf second, W.Lies (buf k ((fieldOf own).off second + wideOf second * p + z)) (ax z)) (hscale : ∀ c < wideOf second / 32, W.Lies (buf k ((fieldOf own).scaleAt ((fieldOf own).scaleOff second) p c)) (sx c)) :
    Shows W (kindOf own second) p fun h => partSum own (entryAt k own second e h) (entryScale k own second e h) ax sx (wideOf second / 32) := by
  intro r i0 t i j n s R y b h0 hr hw hn J hR hin v hv
  have TN := F.totals.toSums
  have Le := lent F.totals.toSums F.counted fun _ _ hr _ ho => F.fed.source W.ha ho hr
  -- it is a load
  have hni : ¬W.H.IsInit r := by rintro ⟨l, x, h⟩; rw [hr] at h; cases h
  obtain ⟨v0, hr', h0', hpc, r0, hP, hr0, hy⟩ : ∃ v0, W.H.ev r = .unit i0 ⟨[k.own (.cell t.1 R (192 * (n % 2) + p % 192))], .read .weak (.feed .tmem) v0⟩ ∧ W.H.ev i0 = .own t (t, i) 0 (.issue .tcLd) ∧ W.pc t i ∈ tcL ∧ ∃ r0, W.Posted t.1 n 5 r0 ∧ (1 ≤ r0 ∧ r0 ≤ 192) ∧ AccOf k t.1 n (r16 r0) (k.own (.cell t.1 R (192 * (n % 2) + p % 192))) := by
    have same : ∀ {t' : Thread k} {i' : Nat} {i1 : W.E} {b' : Access Loc W.E .unit} {y' : Ev Loc}, W.H.ev r = .unit i1 b' → W.H.ev i1 = .own t' (t', i') 0 y' → t' = t ∧ i' = i := fun h1 h2 => by
      rw [hr] at h1; cases h1; rw [h0] at h2; cases h2; exact ⟨rfl, rfl⟩
    have hm2 : 192 * (n % 2) + p % 192 < 512 := by omega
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
  have hfp : W.H.fp r = [k.own (.cell t.1 R (192 * (n % 2) + p % 192))] := cells_fp hr' fun l hl => ⟨_, _, _, List.mem_singleton.1 hl⟩
  refine ⟨0, by rw [hfp]; rfl, ?_⟩
  have from_ : ∀ {w' : W.E} {l : Loc}, W.H.rf w' l r → (∃ m, W.H.wv w' = .num m) ∧ (W.H.fp w')[r16 r0 * R + p % 192]? = some (k.own (.cell t.1 R (192 * (n % 2) + p % 192))) ∧ (W.H.wv w').part 32 (r16 r0 * R + p % 192) = some v := fun {w' l} hrf => by
    have hl := (W.ha.wf.rf_wf _ _ _ hrf).2.2.2
    rw [Exec.In, hfp] at hl
    obtain rfl := List.mem_singleton.1 hl
    obtain ⟨u, i', i1, b', m', g1, g2, g3, g4, g5, g6, g7, g8, g9⟩ := load_from F.runs TN F.counted Le hr' h0' rfl hw hpc hn hP hy hrf
    have hpu := past_of g6
    obtain ⟨hu6, huk⟩ := solo_role g2 hpu (List.mem_append_left _ (List.mem_append_left _ (by rw [g3]; decide)))
    obtain ⟨n', m1, m2, m3, m4, -⟩ := mat_rows TN hu6 huk g2.le hpu (by rw [g3]; decide)
    obtain rfl : n' = n := by omega
    have hld : ld u.1 = u.1.val := by unfold rk at huk; unfold ld; omega
    have both : ∀ {x y : Nat}, x < 8 → W.Posted t.1 n' x y → W.Posted u.1 n' x y := fun hx h => told_both TN m2 hx h (by rw [g1])
    have Ju : W.Tasked u.1 n' (kindOf own second) (p / 192) s := ⟨both (by decide) J.1, both (by decide) J.2.1, both (by decide) J.2.2⟩
    obtain ⟨e', he'⟩ := told_any m2 (x := 1) (by decide)
    obtain rfl := expert_is TN Ju he' m2 he
    obtain ⟨y6, h6⟩ := told_any m2 (x := 6) (by decide)
    obtain ⟨y7, h7⟩ := told_any m2 (x := 7) (by decide)
    have hsz := post_sizes TN Ju.1 h6 h7
    have hy7 : y7 = wideOf second := by cases own <;> cases second <;> simp [kindOf] at hsz <;> simp [wideOf, hsz]
    have hlen : lenAt W u.1 n' = wideOf second / 128 := by
      have := len_is h7 (by rw [hy7]; cases second <;> simp [wideOf])
      omega
    have hrk : rk t < 2 := rk_lt t
    have hct : ld u.1 + rk t = t.1.val := by rw [g1]; unfold ld rk; omega
    have hp192 : 192 * (p / 192) + p % 192 = p := Nat.div_add_mod p 192
    have hcol : p % 192 < r16 r0 := by obtain ⟨x, -, y, hy1, h9⟩ := hy; have h9 := (Prod.mk.inj h9).2; injection h9 with _ _ h9; omega
    have T : W.Task u n' own second (p / 192) s e' r0 (p % 192) ax sx := ⟨Ju, he', both (by decide) hP, hr0.1, hr0.2, hlen, hcol, by rw [hp192]; exact hnum, by rw [hp192]; exact hscale⟩
    have hbeg : begins W u.1 (n' + 1) = begins W u.1 n' + lenAt W u.1 n' := rfl
    have hwide : 4 * lenAt W u.1 n' - 1 + 1 = wideOf second / 32 ∧ 0 < lenAt W u.1 n' := by rw [hlen]; cases second <;> decide
    have := sums F Le T hrk hR (4 * lenAt W u.1 n' - 1) (i := i') (δ := 1) (j := 3) (w := w') (S := v) (by rw [g3]; decide) g5 (by omega) g7 g6 g8 (x1 := R) (y1 := 192 * (n' % 2) + p % 192) (by rw [hct]; exact (g9 _).2 hy) (by
      rw [hwide.1]; exact hv)
    rwa [hct] at this
  obtain ⟨w, hrf⟩ := W.ha.wf.rf_total r _ hrd hin
  obtain ⟨-, o1, o2⟩ := from_ hrf
  have hb := cell_bits W t.1 R (192 * (n % 2) + p % 192)
  exact got (q := 0) hrd (fun w'' l hrf' => by obtain ⟨⟨m, hm⟩, -⟩ := from_ hrf'; rw [hm]; rfl) hrf o1 (by rw [hb]; exact o2) (by rw [hfp]; rfl)

/-- The products of a row's work are these sums. -/
theorem work_sums (F : Finished W) {p q x c : Nat} (A : Sits W own p q x c) : ∃ e m, (if own then e = 0 else m < Arith.blk (rowsFor k C e) ∧ p / 192 = blocksTo k C e + m) ∧
    (∀ h, (workOf k C q x c).firstSum h = partSum own (entryAt k own false e h) (entryScale k own false e h) (workOf k C q x c).row (workOf k C q x c).rowScale (wideOf false / 32)) ∧
    ∀ mid h, (workOf k C q x c).secondSum mid h = partSum own (entryAt k own true e h) (entryScale k own true e h) (fun q => (mid (q / 32)).1.getD (q % 32) 0) (fun c => (mid c).2) (wideOf true / 32) := by
  cases own with
  | true =>
    have A : q = k.r ∧ p = x ∧ c = 6 ∧ x < k.rows := A
    obtain ⟨rfl, -, rfl, -⟩ := A
    exact ⟨0, 0, by rw [ite_eq_left rfl], fun h => rfl, fun mid h => rfl⟩
  | false =>
    obtain ⟨hr, m, h1, h2⟩ := sits_expert F A
    have hc : c < 6 := by obtain ⟨_, _, -, -, -, -, -, -, h⟩ := (A : ∃ _ _, _); exact h
    refine ⟨C.expert k.j q x c % 48, m, by rw [ite_eq_right (by decide)]; exact ⟨h1, h2⟩, fun h => ?_, fun mid h => ?_⟩ <;>
    · unfold workOf entryAt entryScale matByte
      rw [ite_eq_right (by omega), ← hr]; rfl

/-- **The first product, as the epilogue loads it.** -/
theorem first_shown (F : Finished W) {p q x c : Nat} (A : Sits W own p q x c) (hrow : ∀ i < 7168, W.Lies (buf k ((fieldOf own).row + 7168 * p + i)) ((workOf k C q x c).row i)) (hsc : ∀ i < 224, W.Lies (buf k ((fieldOf own).scaleAt (fieldOf own).scale p i)) ((workOf k C q x c).rowScale i)) :
    Shows W (kindOf own false) p (workOf k C q x c).firstSum := by
  obtain ⟨e, m, he, h1, -⟩ := work_sums F A
  rw [show (workOf k C q x c).firstSum = _ from funext h1]
  exact shown F (second := false) he hrow hsc

/-- **The second product, as the epilogue loads it.** -/
theorem second_shown (F : Finished W) {p q x c : Nat} (A : Sits W own p q x c) {mid : Nat → List Nat × Nat} (M : Middle W own p mid) : Shows W (kindOf own true) p ((workOf k C q x c).secondSum mid) := by
  obtain ⟨e, m, he, -, h1⟩ := work_sums F A
  rw [show (workOf k C q x c).secondSum mid = _ from funext (h1 mid)]
  refine shown F (second := true) he (fun z hz => .inl ?_) fun c' hc => .inl (M c' hc).2.2
  have hz : z < 3072 := hz
  have := (M (z / 32) (by omega)).2.1 (z % 32) (Nat.mod_lt _ (by decide))
  rwa [show 32 * (z / 32) + z % 32 = z from Nat.div_add_mod z 32] at this
end World
end Lachesis.MegaMoeEightGpus
