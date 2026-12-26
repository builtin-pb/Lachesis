import Kernels.FA4Causal.CastUse

/-! # What a cell holds at a time -/

namespace Lachesis.FA4Causal
open Front Flow Exec Exec.Ring

variable {k : KLaunch} {d : KDecoded} {q : Call} {pre runs : Thread k → List Rec} {E : Type} {H : Exec (ids (Thread k) Nat Nat Loc) E}

/-- Before time `B` the cell was last written `v`. -/
def CellHolds (k : KLaunch) (q : Call) (runs P : Thread k → List Rec) (ts : Thread k → List (Option Item)) (F' : Thread k → List Item) (H : Exec (ids (Thread k) Nat Nat Loc) E) (c r p B v : Nat) : Prop :=
  ∃ a A, Cel k q runs P ts F' H c r p a ∧ IsUnit H a ∧ H.Writes a ∧ H.In a (.cell c r p) ∧ Tim_ k q runs P ts F' H c a A ∧ A < B ∧ Leaves_ H a c r p v ∧ ∀ w N, Cel k q runs P ts F' H c r p w → IsUnit H w → H.Writes w → Tim_ k q runs P ts F' H c w N → N ≤ A ∨ B ≤ N

namespace Play
variable {P Q : Thread k → List Rec} {ts : Thread k → List (Option Item)} {F' : Thread k → List Item} {z : Thread k → State}
  (W : Play k d q pre runs H P Q ts F' z) {t u v : Thread k} {i i' j j' m n p c g h r s t1 : Nat} {x x' xa : Item} {rc : Rec} {e e' i0 i1 a b f w : E} {y y' : Ev Loc} {en en' : Entry} {op op' : AsyncOp} {b1 b2 : Access Loc E .unit} {A B B' N : Nat} {fp : Fp}
include W

set_option quotPrecheck false in
local notation "Doo" => Do k q runs P ts F' H
set_option quotPrecheck false in
local notation "Celt" => Cel k q runs P ts F' H
set_option quotPrecheck false in
local notation "Tim" => Tim_ k q runs P ts F' H c
set_option quotPrecheck false in
local notation "Hold" => CellHolds k q runs P ts F' H c

/-- When a cell is written. -/
theorem wr_at (hC : Celt c r p w) (hu : IsUnit H w) (hw : H.Writes w) (hN : Tim w N) : ∃ t2 j2 n h, t2 < (world runs c).T ∧ n < 8 ∧ h < 2 ∧ j2 ≤ (world runs c).n k q c t2 ∧ (
    (j2 < (world runs c).n k q c t2 ∧ 128 * h ≤ p ∧ p < 128 * h + 128 ∧ N = 1000 * ((world runs c).K k q c t2 + t2 + j2 + 10) + (100 + (sAt j2 h + n))) ∨
    (j2 < (world runs c).n k q c t2 ∧ n < 4 ∧ 128 * h + 64 + 16 * n ≤ p ∧ p < 128 * h + 64 + 16 * n + 16 ∧ N = 1000 * ((world runs c).K k q c t2 + t2 + j2 + 10) + (500 + if n < 3 then 9 + n else 15)) ∨
    (1 ≤ j2 ∧ 256 + 128 * h ≤ p ∧ p < 256 + 128 * h + 128 ∧ N = 1000 * ((world runs c).K k q c t2 + t2 + j2 + 10) + (100 + (mAt k q c (world runs c) t2 j2 h + if n < 6 then 6 + n else 8 + n))) ∨
    (1 ≤ j2 ∧ j2 < (world runs c).n k q c t2 ∧ 256 + 128 * h + 16 * n ≤ p ∧ p < 256 + 128 * h + 16 * n + 16 ∧ N = 1000 * ((world runs c).K k q c t2 + t2 + j2 + 10) + (300 + (50 * h + 6 + 2 * n)) ∧
      ∃ t' : Thread k, t'.1.val = c ∧ (8 ≤ wp t' ∧ wp t' < 12) ∧ r = 32 * (wp t' % 4) + ln t' ∧ ∃ s, (⟨t2 + 1, j2, 50 * h + 6 + 2 * n, .tcst s (256 + 128 * h + 16 * n) 16⟩ : Entry) ∈ prog k q c (world runs c) (wp t') (ln t'))) := by
  obtain ⟨i9, b9, h9⟩ := hu
  have wr {i0 : E} {b1 : Access Loc E .unit} (he : H.ev w = .unit i0 b1) : b1.op.writes = true := by simpa [Exec.Writes, acc?, he] using hw
  cases hC with
  | grant D => rw [D.ev] at h9; cases h9
  | free D => rw [D.ev] at h9; cases h9
  | prob D he _ _ _ _ _ _ _ _ hb => have := wr he; rw [hb] at this; cases this
  | ld D he => have := wr he; cases this
  | out D he => have := wr he; cases this
  | @score t x i i0 b1 t1 j h n _ D he hc hl hx ht hj hh hn hb1 hf hp =>
    have ea := W.tim_is D he hc hN
    rw [place_of hx, tau_12 hl.1 ht] at ea
    exact ⟨t1, j, n, h, ht, hn, hh, hj.le, .inl ⟨hj, hp.1, hp.2, ea⟩⟩
  | @st t x i i0 t1 j n _ _ D he hc hw1 hx ht hj hn hr hp =>
    have ea := W.tim_is D he hc hN
    rw [place_of hx, tau_8 hw1 ht, ite_eq_right (by split <;> omega)] at ea
    exact ⟨t1, j, n, _, ht, by omega, by omega, hj.le, .inr (.inl ⟨hj, hn, hp.1, hp.2, ea⟩)⟩
  | @sum t x i i0 b1 t1 j h n _ D he hc hl hx ht h1 hj hh hn hb1 hf hp =>
    have ea := W.tim_is D he hc hN
    rw [place_of hx, tau_12 hl.1 ht] at ea
    exact ⟨t1, j, n, h, ht, hn, hh, hj, .inr (.inr (.inl ⟨h1, hp.1, hp.2, ea⟩))⟩
  | @again t x i i0 t1 j h n sc p2 p3 w b1 D he hc hw1 hx ht h1 hj hh hn hs hb1 hf hr hp =>
    obtain rfl : w = true := by cases w <;> [(obtain ⟨_, e⟩ := hb1; have := wr he; rw [e] at this; cases this); rfl]
    have ea := W.tim_is D he hc hN
    rw [place_of hx, tau_11 hw1 ht] at ea
    exact ⟨t1, j, n, h, ht, hn, hh, hj.le, .inr (.inr (.inr ⟨h1, hj, hp.1, hp.2, by rw [ea, ite_eq_left rfl]; omega, t, hc, hw1, hr, sc, by
      have hm := W.ent D.seen.choose_spec.came
      subst hc; rw [hx] at hm; simp only [↓reduceIte] at hm
      rw [show 50 * h + 6 + 2 * n = 50 * h + 5 + 2 * n + 1 by omega]; exact hm⟩))⟩

omit W in
theorem holds_later (h : Hold r p B v') (hB : B ≤ B') (hq : ∀ w N, Celt c r p w → IsUnit H w → H.Writes w → Tim w N → N < B ∨ B' ≤ N) : Hold r p B' v' := by
  obtain ⟨a, A, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  refine ⟨a, A, h1, h2, h3, h4, h5, by omega, h7, fun w N g1 g2 g3 g4 => ?_⟩
  rcases h8 w N g1 g2 g3 g4 with h | h
  · exact .inl h
  · rcases hq w N g1 g2 g3 g4 with h' | h'
    · omega
    · exact .inr h'

variable (hP : ∀ t, P t = runs t)
include hP

/-- What a unit's read of a cell takes is what the cell holds. -/
theorem reads_ {l : Loc} (hue : IsUnit H e) (hre : H.Reads e) (hB : Tim e B) (hl : l = .cell c r p) {v : Nat} (hh : Hold r p B v) (hrf : H.rf w l e) : Leaves_ H w c r p v := by
  subst hl
  obtain ⟨a, A, h1, h2, h3, h4, h5, h6, h7, h8⟩ := hh
  have hle := (W.ha.wf.rf_wf _ _ _ hrf).2.2.2
  have hni : ¬H.IsInit e := by obtain ⟨_, _, h⟩ := hue; rintro ⟨_, _, h'⟩; rw [h] at h'; cases h'
  rw [W.takes hP (W.cel_at hP hni hle).2.2 hue hre hB h1 h2 h3 h5 h6 h4 h8 hrf]
  exact h7

/-- A write leaves what it wrote. -/
theorem holds_of {v : Nat} (hu : IsUnit H w) (hw : H.Writes w) (hT : Tim w A) (hl : Leaves_ H w c r p v) : Hold r p (A + 1) v := by
  have hin : H.In w (.cell c r p) := by obtain ⟨_, _, _, h, _⟩ := hl; exact List.mem_of_getElem? h
  have hni : ¬H.IsInit w := by obtain ⟨_, _, h⟩ := hu; rintro ⟨_, _, h'⟩; rw [h] at h'; cases h'
  exact ⟨w, A, (W.cel_at hP hni hin).2.2, hu, hw, hin, hT, Nat.lt_succ_self _, hl, fun _ N _ _ _ _ => by omega⟩


variable (ht : t1 < (world runs c).T) (hh : h < 2)
include ht hh

omit hP ht W in
theorem at_bounds (j n : Nat) : 10 ≤ sAt j h ∧ sAt j h ≤ 55 ∧ 2 ≤ mAt k q c (world runs c) t1 j h ∧ mAt k q c (world runs c) t1 j h ≤ 34 ∧ (6 + n ≤ if n < 6 then 6 + n else 8 + n) ∧ (if n < 6 then 6 + n else 8 + n) ≤ 8 + n ∧ (9 ≤ if n < 3 then 9 + n else 15) ∧ (if n < 3 then 9 + n else 15) ≤ 15 := by
  unfold sAt mAt; split_ifs <;> omega

omit hP ht hh in
/-- When a cell is written, roughly. -/
theorem wr_near (hC : Celt c r p w) (hu : IsUnit H w) (hw : H.Writes w) (hN : Tim w N) (t1 : Nat) : ∃ t2 j2 z, (t2 < t1 → (world runs c).K k q c t2 + t2 + j2 < (world runs c).K k q c t1 + t1) ∧ (t1 < t2 → (world runs c).K k q c t1 + (world runs c).n k q c t1 + t1 < (world runs c).K k q c t2 + t2) ∧ N = 1000 * ((world runs c).K k q c t2 + t2 + j2 + 10) + z ∧ 100 ≤ z ∧ z < 600 ∧
    (t2 = t1 → ∃ n h, n < 8 ∧ h < 2 ∧ j2 ≤ (world runs c).n k q c t1 ∧ (
      (j2 < (world runs c).n k q c t1 ∧ 128 * h ≤ p ∧ p < 128 * h + 128 ∧ z = 100 + (sAt j2 h + n)) ∨
      (j2 < (world runs c).n k q c t1 ∧ n < 4 ∧ 128 * h + 64 + 16 * n ≤ p ∧ p < 128 * h + 64 + 16 * n + 16 ∧ z = 500 + if n < 3 then 9 + n else 15) ∨
      (1 ≤ j2 ∧ 256 + 128 * h ≤ p ∧ p < 256 + 128 * h + 128 ∧ z = 100 + (mAt k q c (world runs c) t1 j2 h + if n < 6 then 6 + n else 8 + n)) ∨
      (1 ≤ j2 ∧ j2 < (world runs c).n k q c t1 ∧ 256 + 128 * h + 16 * n ≤ p ∧ p < 256 + 128 * h + 16 * n + 16 ∧ z = 300 + (50 * h + 6 + 2 * n) ∧
        ∃ t' : Thread k, t'.1.val = c ∧ (8 ≤ wp t' ∧ wp t' < 12) ∧ r = 32 * (wp t' % 4) + ln t' ∧ ∃ s, (⟨t1 + 1, j2, 50 * h + 6 + 2 * n, .tcst s (256 + 128 * h + 16 * n) 16⟩ : Entry) ∈ prog k q c (world runs c) (wp t') (ln t')))) := by
  obtain ⟨t2, j2, n2, h2, g1, g2, g3, g4, g5⟩ := W.wr_at hC hu hw hN
  have g := K_all (k := k) (q := q) (world runs c) c t1 t2
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8⟩ := at_bounds (k := k) (q := q) (runs := runs) (c := c) (t1 := t2) g3 j2 n2
  rcases g5 with ⟨g5, g6, g7, e⟩ | ⟨g5, g6, g7, g8, e⟩ | ⟨g5, g6, g7, e⟩ | ⟨g5, g6, g7, g8, e, g9⟩
  · exact ⟨t2, j2, _, fun h => by have := g.2.1 h; omega, fun h => by have := g.1 h; omega, e, by omega, by omega, fun h => by subst h; exact ⟨n2, h2, g2, g3, g4, .inl ⟨g5, g6, g7, rfl⟩⟩⟩
  · exact ⟨t2, j2, _, fun h => by have := g.2.1 h; omega, fun h => by have := g.1 h; omega, e, by omega, by generalize (if n2 < 3 then 9 + n2 else 15) = q9 at *; omega, fun h => by subst h; exact ⟨n2, h2, g2, g3, g4, .inr (.inl ⟨g5, g6, g7, g8, rfl⟩)⟩⟩
  · exact ⟨t2, j2, _, fun h => by have := g.2.1 h; omega, fun h => by have := g.1 h; omega, e, by omega, by generalize (if n2 < 6 then 6 + n2 else 8 + n2) = q9 at *; omega, fun h => by subst h; exact ⟨n2, h2, g2, g3, g4, .inr (.inr (.inl ⟨g5, g6, g7, rfl⟩))⟩⟩
  · exact ⟨t2, j2, _, fun h => by have := g.2.1 h; omega, fun h => by have := g.1 h; omega, e, by omega, by omega, fun h => by subst h; exact ⟨n2, h2, g2, g3, g4, .inr (.inr (.inr ⟨g5, g6, g7, g8, rfl, g9⟩))⟩⟩

set_option hygiene false in
/-- Nothing is written there meanwhile: the parts before, this one, the next, those after. -/
macro "still" a:term:max b:term:max : tactic => `(tactic| (
  refine holds_later hv (by (try unfold sAt); (try unfold mAt); (try split_ifs) <;> omega) fun w N hC hu hw hN => ?_
  obtain ⟨t2, j2, z, g1, g2, rfl, g3, g4, g5⟩ := W.wr_near hC hu hw hN t1
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8⟩ := at_bounds (k := k) (q := q) (runs := runs) (c := c) (t1 := t1) hh j $a
  obtain ⟨-, -, d3, d4, -⟩ := at_bounds (k := k) (q := q) (runs := runs) (c := c) (t1 := t1) hh (j + 1) $a
  obtain ⟨-, -, -, -, c5, c6, -⟩ := at_bounds (k := k) (q := q) (runs := runs) (c := c) (t1 := t1) hh j $b
  rcases Nat.lt_trichotomy t2 t1 with h9 | h9 | h9
  · left; have := g1 h9; omega
  · subst h9
    replace g5 := g5 rfl
    obtain ⟨n2, h2, e1, e2, e3, g5⟩ := g5
    clear g1 g2
    rcases (show j2 < j ∨ j2 = j ∨ j2 = j + 1 ∨ j + 1 < j2 by omega) with h9 | rfl | rfl | h9
    · left; omega
    · rcases g5 with ⟨g5, g6, g7, rfl⟩ | ⟨g5, g6, g7, g8, rfl⟩ | ⟨g5, g6, g7, rfl⟩ | ⟨g5, g6, g7, g8, rfl, g9⟩
      all_goals first | omega | (obtain rfl : h2 = h := by omega
                                 clear b1 b2 b3 b4 b5 b6 b7 b8 d3 d4 c5 c6
                                 (try unfold sAt); (try unfold mAt); (try split_ifs) <;> first | contradiction | omega)
    · rcases g5 with ⟨g5, g6, g7, rfl⟩ | ⟨g5, g6, g7, g8, rfl⟩ | ⟨g5, g6, g7, rfl⟩ | ⟨g5, g6, g7, g8, rfl, g9⟩
      all_goals first | omega | (obtain rfl : h2 = h := by omega
                                 clear b1 b2 b3 b4 b5 b6 b7 b8 d3 d4 c5 c6
                                 (try unfold sAt); (try unfold mAt); (try split_ifs) <;> first | contradiction | omega)
    · right; omega
  · right; have := g2 h9; omega))

set_option quotPrecheck false in
local notation "G_" j => 1000 * ((world runs c).K k q c t1 + t1 + j + 10)

/-- From a block's last scores to the loads. -/
theorem still_scores {v : Nat} (hj : j < (world runs c).n k q c t1) (hp : 128 * h ≤ p ∧ p < 128 * h + 128) (hi : i < 4) (hv : Hold r p ((G_ j) + (100 + (sAt j h + 7)) + 1) v) : Hold r p ((G_ j) + (200 + (3 + i))) v := by
  still 0 0
/-- From a store of probabilities to the products. -/
theorem still_prob {v : Nat} (hj : j < (world runs c).n k q c t1) (hn : n < 4) (hp : 128 * h + 64 + 16 * n ≤ p ∧ p < 128 * h + 64 + 16 * n + 16) (hi : i < 8) (hv : Hold r p ((G_ j) + (500 + if n < 3 then 9 + n else 15) + 1) v) :
    Hold r p ((G_ (j + 1)) + (100 + (mAt k q c (world runs c) t1 (j + 1) h + if i < 6 then 6 + i else 8 + i))) v := by
  still n i
/-- From one product of the sums to the next. -/
theorem still_sum {v : Nat} (h1 : 1 ≤ j) (hj : j ≤ (world runs c).n k q c t1) (hp : 256 + 128 * h ≤ p ∧ p < 256 + 128 * h + 128) (hi : i + 1 < 8) (hv : Hold r p ((G_ j) + (100 + (mAt k q c (world runs c) t1 j h + if i < 6 then 6 + i else 8 + i)) + 1) v) :
    Hold r p ((G_ j) + (100 + (mAt k q c (world runs c) t1 j h + if i + 1 < 6 then 6 + (i + 1) else 8 + (i + 1)))) v := by
  still i (i + 1)
/-- From a block's last sums to the loads that scale them, -/
theorem still_load {v : Nat} (h1 : 1 ≤ j) (hj : j < (world runs c).n k q c t1) (hn : n < 8) (hp : 256 + 128 * h + 16 * n ≤ p ∧ p < 256 + 128 * h + 16 * n + 16) (hv : Hold r p ((G_ j) + (100 + (mAt k q c (world runs c) t1 j h + 15)) + 1) v) :
    Hold r p ((G_ j) + (300 + (50 * h + 5 + 2 * n))) v := by
  still n 0
/-- to those at the tile's end, -/
theorem still_out {v : Nat} (hj : j = (world runs c).n k q c t1) (h1 : 1 ≤ j) (hn : n < 8) (hp : 256 + 128 * h + 16 * n ≤ p ∧ p < 256 + 128 * h + 16 * n + 16) (hv : Hold r p ((G_ j) + (100 + (mAt k q c (world runs c) t1 j h + 15)) + 1) v) :
    Hold r p ((G_ j) + (300 + (50 * h + 7 + 3 * n))) v := by
  still n 0
/-- from the scaled sums to the next products, -/
theorem still_again {v : Nat} (h1 : 1 ≤ j) (hj : j < (world runs c).n k q c t1) (hn : n < 8) (hp : 256 + 128 * h + 16 * n ≤ p ∧ p < 256 + 128 * h + 16 * n + 16) (hv : Hold r p ((G_ j) + (300 + (50 * h + 6 + 2 * n)) + 1) v) :
    Hold r p ((G_ (j + 1)) + (100 + (mAt k q c (world runs c) t1 (j + 1) h + 6))) v := by
  still n 0
/-- and where the row's lane does not store them again. -/
theorem still_next {v : Nat} (h1 : 1 ≤ j) (hj : j < (world runs c).n k q c t1) (hp : 256 + 128 * h ≤ p ∧ p < 256 + 128 * h + 128) (hno : ∀ w, Celt c r p w → IsUnit H w → H.Writes w → ¬Tim w ((G_ j) + (300 + (50 * h + 6 + 2 * ((p - (256 + 128 * h)) / 16))))) (hv : Hold r p ((G_ j) + (100 + (mAt k q c (world runs c) t1 j h + 15)) + 1) v) :
    Hold r p ((G_ (j + 1)) + (100 + (mAt k q c (world runs c) t1 (j + 1) h + 6))) v := by
  refine holds_later hv (by unfold mAt; split_ifs <;> omega) fun w N hC hu hw' hN => ?_
  obtain ⟨t2, j2, z, g1, g2, rfl, g3, g4, g5⟩ := W.wr_near hC hu hw' hN t1
  obtain ⟨-, -, d1, d2, -⟩ := at_bounds (k := k) (q := q) (runs := runs) (c := c) (t1 := t1) hh j 0
  obtain ⟨-, -, d3, d4, -⟩ := at_bounds (k := k) (q := q) (runs := runs) (c := c) (t1 := t1) hh (j + 1) 0
  rcases Nat.lt_trichotomy t2 t1 with h9 | h9 | h9
  · left; have := g1 h9; omega
  · subst h9
    replace g5 := g5 rfl
    obtain ⟨n2, h2, e1, e2, e3, g5⟩ := g5
    clear g1 g2
    obtain ⟨-, -, -, -, c5, c6, -⟩ := at_bounds (k := k) (q := q) (runs := runs) (c := c) (t1 := t2) hh j n2
    rcases (show j2 < j ∨ j2 = j ∨ j2 = j + 1 ∨ j + 1 < j2 by omega) with h9 | rfl | rfl | h9
    · left; omega
    · rcases g5 with ⟨g5, g6, g7, rfl⟩ | ⟨g5, g6, g7, g8, rfl⟩ | ⟨g5, g6, g7, rfl⟩ | ⟨g5, g6, g7, g8, rfl, -⟩
      · omega
      · omega
      · obtain rfl : h2 = h := by omega
        left; omega
      · exfalso
        obtain rfl : h2 = h := by omega
        obtain rfl : n2 = (p - (256 + 128 * h2)) / 16 := by omega
        exact hno w hC hu hw' hN
    · rcases g5 with ⟨g5, g6, g7, rfl⟩ | ⟨g5, g6, g7, g8, rfl⟩ | ⟨g5, g6, g7, rfl⟩ | ⟨g5, g6, g7, g8, rfl, -⟩
      · omega
      · omega
      · obtain rfl : h2 = h := by omega
        right; omega
      · right; omega
    · right; omega
  · right; have := g2 h9; omega
end Play
end Lachesis.FA4Causal
