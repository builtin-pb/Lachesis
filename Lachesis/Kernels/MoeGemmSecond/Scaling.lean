import Kernels.MoeGemmSecond.Values

/-! # The scales in the cells

The turned scales lie as the products read them: each row of a warp's 32 has four words, one of each 32 of the copied 128; and each warp's rows have the same.
-/

namespace Lachesis.MoeGemmSecond
open Front Exec GemmListener.Ring
open Flow (State)

variable {k : KLaunch} {d : KDecoded}

theorem by_get {c o n q : Nat} (h : q < n) : (by_ c o n)[q]? = some (sm c (o + q)) := by unfold by_; simp [h]
theorem by_index {c o n q p : Nat} (h : (by_ c o n)[q]? = some (sm c p)) : q < n ∧ p = o + q := by
  unfold by_ at h
  simp only [List.getElem?_map, Option.map_eq_some_iff] at h
  obtain ⟨j, hj, h⟩ := h
  obtain ⟨h1, rfl⟩ := List.getElem?_eq_some_iff.1 hj
  simp only [List.length_range] at h1
  simp only [List.getElem_range] at h
  exact ⟨h1, (Play.sm_inj h).2.symm⟩

theorem bits_mod32 {n b : Nat} (hb : b < 4) : bits (n % 2 ^ 32) (8 * b) 8 = bits n (8 * b) 8 := by
  unfold bits; exact bits_mod _ _ _ _ (by omega)

theorem spot_scale {β q0 b : Nat} (hβ : β = 2 ∨ β = 3) : (matOf β).spot 0 q0 b = 4 * q0 + b ∧ (matOf β).box = (128, 1, 16) ∧ (matOf β).elem = 4 := by
  rcases hβ with rfl | rfl
  all_goals
    refine ⟨?_, rfl, rfl⟩
    change (0 * (128 * 4) + q0 * 4 + b) ^^^ (0 * (128 * 4) + q0 * 4 + b) / 128 % 1 * 16 = _
    rw [Nat.mod_one, Nat.zero_mul, Nat.xor_zero]; omega

/-- The scale of kind `β` for a row's, or a token's, place `q` in the tile: byte `b` of its word. -/
def scaleOf (k : KLaunch) (c g β q b : Nat) : Nat := (matOf β).byte k (srcOf k c g (matOf β)).2.2 ((srcOf k c g (matOf β)).2.1 + q) b

namespace Over
variable {runs : Thread k → List Rec} {E : Type} {H : Exec (ids (Thread k) Nat Nat Loc) E} {P Q : Thread k → List Rec} {ts : Thread k → List (Option Entry)} {F' : Thread k → List Entry} {z : Thread k → State}
variable (O : Over k d runs H P Q ts F' z) {t u : Thread k} {i i' j j' k' c o m n p q g g' β κ κ' : Nat} {x x' : Entry} {rc : Rec} {e e' a b w r f i0 i1 : E} {src : E} {y y' : Ev Loc} {l : Loc}
include O

set_option quotPrecheck false in
local notation "Doo" => Do k d runs P ts H

/-- **The turned scales**: lane `L` leaves, in its four words, the scales of the places `L`, `32 + L`, `64 + L` and `96 + L`. -/
theorem turned (h : Play.Stg k d runs P ts H c g β 2 w) (hc : c < 148) (hg : g < 16 * its k c) {L q b : Nat} (hL : L < 32) (hq : q < 4) (hb : b < 4) (hl : H.In w (sm c (offB β (g % 8) + 16 * L + 4 * q + b))) (hrow : β = 2 → 128 * rowOf k (c + 148 * (g / 16)) + (32 * q + L) < count k (expertOf k (c + 148 * (g / 16)))) :
    Leaves H w (sm c (offB β (g % 8) + 16 * L + 4 * q + b)) (scaleOf k c g β (32 * q + L) b) := by
  cases h with
  | @turn t x i _ o n D hc' hw hβ hn h4 ho =>
    subst hc'
    obtain ⟨j, hj, rfl⟩ := ho
    have hl' : sm t.1 (offB β (g % 8) + 16 * L + 4 * q + b) ∈ by_ t.1 (offB β (g % 8) + 16 * ln t + 4 * j) 4 := by simpa [Exec.In, Exec.fp, D.ev, Ev.fp] using hl
    obtain ⟨-, h1, h2⟩ := Play.sm_by hl'
    obtain ⟨rfl, rfl⟩ : L = ln t ∧ q = j := by omega
    obtain ⟨⟨rc, hs⟩, hev⟩ := id D
    obtain ⟨jj, -, hjj, -⟩ := O.W.index_eq hs hev hev
    obtain ⟨of, hact, hfp⟩ := O.W.stv_index hs hjj
    -- which of the four
    have hof : of (ln t) = offB β (g % 8) + 16 * ln t := by
      obtain ⟨mm, hm⟩ : ∃ mm, (⟨1, 64 * g + 6 * (β - 1), mm, .stv fun q => offB β (g % 8) + 16 * q⟩ : Entry) ∈ plan t := by
        rcases hβ with rfl | rfl
        · exact ⟨_, in2 k t.1 (wp t) _ hw hg (y := ⟨1, 64 * g + 6, 6 + 2 * (g / 4) + 1, .stv fun q => sfaAt (g % 8) + 16 * q⟩) (by unfold step2; simp [h4])⟩
        · exact ⟨_, in2 k t.1 (wp t) _ hw hg (y := ⟨1, 64 * g + 12, 6 + 2 * (g / 4) + 2, .stv fun q => sfbAt (g % 8) + 16 * q⟩) (by unfold step2; simp [h4])⟩
      rw [O.entry D hm hn.1 hn.2] at hact
      cases hact; rfl
    have := Play.by_inj (by decide) hfp
    obtain rfl : jj = q := by omega
    obtain ⟨i1, x1, rc1, v, m, hs1, a1, a2, a3, a4, a5⟩ := O.turned_from hs hw hg h4 hβ hn hq hjj
    obtain ⟨r, Dr⟩ := O.W.do_ O.X hs1 (j := 0) (p := 0) (by rw [a3]; rfl)
    have hrd : H.Reads r := by simp [Exec.Reads, acc?, Dr.ev, Op.reads]
    have hob : H.obj r = false := by simp [Exec.obj, acc?, Dr.ev, Op.mapR, Op.obj]
    have hrv : H.rv r = v := by simp [Exec.rv, acc?, Dr.ev, Op.mapR, Op.rv?]
    have hR : Rg β (g % 8) (offB β (g % 8) + 128 * jj + 4 * ln t + b) := by
      refine ⟨Nat.mod_lt _ (by decide), by omega, by omega, ?_⟩
      have : lenB β = 512 := by rcases hβ with rfl | rfl <;> rfl
      omega
    have hfr : (H.fp r)[b]? = some (sm t.1 (offB β (g % 8) + 128 * jj + 4 * ln t + b)) := by simp only [Exec.fp, Dr.ev, Ev.fp]; exact by_get hb
    obtain ⟨w', hrf⟩ := O.ha.wf.rf_total r _ hrd (List.mem_of_getElem? hfr)
    have hst : Play.Stg k d runs P ts H t.1 g β 1 r := .load Dr rfl hw hβ ⟨a1, jj, hq, a2⟩ h4
    have hw0 := O.stage_from hst (.inl rfl) hc hg hR (List.mem_of_getElem? hfr) hrf
    rw [ite_eq_right (by omega)] at hw0
    obtain ⟨s1, s2, s3⟩ := spot_scale (q0 := 32 * jj + ln t) (b := b) hβ
    have hfill := O.fill hw0 hc hg (by omega) (q1 := 0) (q0 := 32 * jj + ln t) (b := b) (by rw [s2]; decide) (by rw [s2]; simp only; omega) (by rw [s3]; exact hb) hrow (by omega)
    rw [s1, show offB β (g % 8) + (4 * (32 * jj + ln t) + b) = offB β (g % 8) + 128 * jj + 4 * ln t + b by omega] at hfill
    have hgot := O.gets hrf hfill hfr hob
    rw [O.bits_sm, hrv] at hgot
    obtain ⟨N, hN⟩ := O.num hrd hob
    rw [hrv] at hN; subst hN
    refine ⟨b, by simp only [Exec.fp, D.ev, Ev.fp]; exact by_get hb, ?_⟩
    rw [O.bits_sm, show H.wv w = .num n by simp [Exec.wv, acc?, D.ev, Op.mapR]]
    change m = N % 2 ^ (8 * 4) at a4
    subst a4 a5
    change some (bits (N % 2 ^ 32 % 2 ^ 32) (8 * b) 8) = _
    rw [bits_mod32 hb, bits_mod32 hb]
    exact hgot

/-- **A row's scales in the cells**: column `q` of row `R` holds the four scales of place `32 q + R mod 32`. -/
theorem scale_cell (h : ScaleW k d runs P ts H c g β w) (hc : c < 148) (hβ : β = 2 ∨ β = 3) {R : Nat} (hq : q < 4) (hl : H.In w (.cell c R (Play.colOfB β + q))) (hrow : β = 2 → 128 * rowOf k (c + 148 * (g / 16)) + (32 * q + R % 32) < count k (expertOf k (c + 148 * (g / 16)))) :
    ∃ W, Leaves H w (.cell c R (Play.colOfB β + q)) W ∧ ∀ b < 4, bits W (8 * b) 8 = scaleOf k c g β (32 * q + R % 32) b := by
  obtain ⟨t, x, i, i0, ⟨fp, op⟩, w4, D, hw, hlead, hct, ⟨hg, h4⟩, hn, he, ⟨src, rfl⟩, hw4, hfp⟩ := h
  have hgt : g < 16 * its k t.1 := by rw [O.W.its_c hct]; exact hg
  obtain ⟨mm, hm⟩ : ∃ mm, (⟨1, 64 * g + 7 + β, mm, .cp (offB β (g % 8)) (Play.colOfB β)⟩ : Entry) ∈ plan t := by
    have hl' : ln t = Elected k t.1 (wp t) := hlead
    exact ⟨_, in1 k t.1 (wp t) (ln t = Elected k t.1 (wp t)) hw (by rw [hct]; unfold ld; omega) (g := g) hgt (y := ⟨1, 64 * g + 7 + β, 6 + 8 * g + g / 16 + 3, .cp (offB β (g % 8)) (Play.colOfB β)⟩) (by
      unfold step1 step1b MoeGemmSecond.only; rcases hβ with rfl | rfl <;> simp [hl', h4, offB, Play.colOfB])⟩
  have hact : x.act = .cp (offB β (g % 8)) (Play.colOfB β) := by rw [O.entry D hm hn.1 hn.2]
  have hin : Loc.cell c R (Play.colOfB β + q) ∈ fp := by simpa [Exec.In, Exec.fp, he] using hl
  obtain ⟨s, v, h', hh', hch, hR, -, -, hsrc, hs, hfp'⟩ := O.scaled D hact he hin
  have hrd : H.Reads src := by simp [Exec.Reads, acc?, hsrc, Op.reads]
  have hob : H.obj src = false := by simp [Exec.obj, acc?, hsrc, Op.obj]
  have hrv : H.rv src = v := by simp [Exec.rv, acc?, hsrc, Op.rv?]
  have h512 : lenB β = 512 := by rcases hβ with rfl | rfl <;> rfl
  have hst : Play.Stg k d runs P ts H c g β 3 src := by
    refine .use D ⟨rfl, rfl, rfl⟩ hct hw hlead ⟨hn.1, by omega, by omega⟩ (fun _ => h4) hsrc ?_ fun l hl => ?_
    · intro e; have := hs 0 (by decide); rw [e] at this; cases this
    · have : ∀ l ∈ s, ∃ p, l = sm c p := by
        intro l hl
        obtain ⟨r1, u1, j1, b1, hw1⟩ := O.work D hsrc
        have hac := hw1.acc; have hfp1 := hw1.fp; have hr1 := hw1.read
        rw [hact] at hac
        have hcp := hw1.copy
        have hin1 : l ∈ b1.fp := by rw [← hfp1]; exact hl
        cases hac with
        | @cpS _ _ h2 _ _ _ hh2 _ _ hss =>
          obtain ⟨p, rfl, -⟩ := mem_by.1 (hss l hin1)
          -- the block is the one of the first place
          have h0 : sm c (offB β (g % 8) + 0) ∈ s := List.mem_of_getElem? (hs 0 (by decide))
          have h0' := hss (sm c (offB β (g % 8) + 0)) (by simp only at hfp1; rw [← hfp1]; exact h0)
          obtain ⟨p', h3, -⟩ := mem_by.1 h0'
          exact ⟨p, by rw [(Play.sm_inj h3).1]⟩
        | cpW => obtain ⟨_, h6, -⟩ := hcp _ rfl; cases h6
      exact this l hl
  have key (b : Nat) (hb : b < 4) : v.part 8 (16 * (R % 32) + 4 * q + b) = some (scaleOf k c g β (32 * q + R % 32) b) := by
    have hfr : (H.fp src)[16 * (R % 32) + 4 * q + b]? = some (sm c (offB β (g % 8) + 16 * (R % 32) + 4 * q + b)) := by
      simp only [Exec.fp, hsrc]
      rw [show offB β (g % 8) + 16 * (R % 32) + 4 * q + b = offB β (g % 8) + (16 * (R % 32) + 4 * q + b) by omega]
      simpa using hs (16 * (R % 32) + 4 * q + b) (by omega)
    obtain ⟨w', hrf⟩ := O.ha.wf.rf_total src _ hrd (List.mem_of_getElem? hfr)
    have hw2 := O.stage_from hst (.inr rfl) hc hg ⟨Nat.mod_lt _ (by decide), by omega, by omega, by omega⟩ (List.mem_of_getElem? hfr) hrf
    rw [ite_eq_left ⟨rfl, by omega⟩] at hw2
    have := O.gets hrf (O.turned hw2 hc hg (Nat.mod_lt _ (by decide)) hq hb (O.ha.wf.rf_wf _ _ _ hrf).2.2.1 hrow) hfr hob
    rwa [O.bits_sm, hrv] at this
  obtain ⟨N, hN⟩ := O.num hrd hob
  rw [hrv] at hN; subst hN
  refine ⟨bits N (32 * (4 * (R % 32) + q)) 32, ⟨4 * (R % 32) + q, ?_, ?_⟩, fun b hb => ?_⟩
  · simp only [Exec.fp, he, hfp']
    rw [range_flatMap_at (n := 4) (fun _ => by simp) (by omega) hq, List.getElem?_map, List.getElem?_range hq]
    simp only [Option.map_some, Option.some.injEq, Loc.cell.injEq, true_and, and_true]; omega
  · rw [O.bits_cell, show H.wv w = H.rv src by simp [Exec.wv, he, acc?], hrv]; rfl
  · have := key b hb
    change some (bits N (8 * (16 * (R % 32) + 4 * q + b)) 8) = _ at this
    rw [← Option.some.inj this]
    unfold bits
    rw [bits_mod _ _ _ _ (by omega), Nat.div_div_eq_div_mul, ← pow_add]; congr 3; omega
end Over
end Lachesis.MoeGemmSecond
