import Kernels.FA4Causal.CastTile

/-! # A tile's numbers in Tensor Memory, row by row -/

namespace Lachesis.FA4Causal
open Front Flow Exec Exec.Ring

variable {k : KLaunch} {d : KDecoded} {q : Call} {pre runs : Thread k → List Rec} {E : Type} {H : Exec (ids (Thread k) Nat Nat Loc) E}

/-- **What two lanes of row `r` of a half find in Tensor Memory through a tile**: `s` the scores `X`, of which it makes the weights `D` that it stores; `g` the sums `O`, which it may scale to `V` between two blocks, and has at the end. -/
structure Cells_ (k : KLaunch) (d : KDecoded) (q : Call) (runs P : Thread k → List Rec) (ts : Thread k → List (Option Item)) (F' : Thread k → List Item) (s g : Thread k) (L n t0 us r : Nat) (X O : Nat → Nat → Nat) : Prop where
  scores : ∀ j < n, ∀ m < 128, Eight (fun f => cell k d q .q ((q.row0 L + 128 * us + r : Nat) : Int) f (q.tileH L) (q.tileB L)) (fun f => cell k d q .k (q.key0 L j + ((m : Nat) : Int)) f (q.tileH L) (q.tileB L)) 0 (X j m)
  small : ∀ j m, X j m < 2 ^ 32 ∧ O j m < 2 ^ 32
  seen : ∀ j < n, ∀ i < 4, ∀ e < 32, ∀ v, Loaded k q runs P ts F' s (t0 + 1, j, 3 + i) e v → v = .num (X j (32 * i + e))
  sums : ∀ D V : Nat → Nat → Nat, (∀ j < n, ∀ i < 4, ∀ e < 16, Stored k q runs P ts F' s (t0 + 1, j, if i < 3 then 9 + i else 15) e (D j (16 * i + e))) →
    (∀ j, 1 ≤ j → j < n → (∀ i < 8, ∀ e < 16, Stored k q runs P ts F' g (t0 + 1, j, 50 * us + 6 + 2 * i) e (V j (16 * i + e))) ∨ (∃ p, (⟨t0 + 1, j, 50 * us + 3, .vote p false⟩ : Entry) ∈ prog k q g.1 (wld runs g) (wp g) (ln g)) ∧ ∀ c < 128, V j c = O (j - 1) c) →
    ∀ j < n, ∀ c < 128, Eight (fun m => bits (D j (m / 2)) (16 * (m % 2)) 16) (fun m => cell k d q .v (q.key0 L j + ((m : Nat) : Int)) c (q.tileH L) (q.tileB L)) (if j = 0 then 0 else V j c) (O j c)
  taken : ∀ j, 1 ≤ j → j < n → ∀ i < 8, ∀ e < 16, ∀ v, Loaded k q runs P ts F' g (t0 + 1, j, 50 * us + 5 + 2 * i) e v → v = .num (O (j - 1) (16 * i + e))
  last : ∀ i < 8, ∀ e < 16, ∀ v, Loaded k q runs P ts F' g (t0 + 1, n, 50 * us + 7 + 3 * i) e v → v = .num (O (n - 1) (16 * i + e))

namespace Play
variable {P Q : Thread k → List Rec} {ts : Thread k → List (Option Item)} {F' : Thread k → List Item} {z : Thread k → State}
  (W : Play k d q pre runs H P Q ts F' z) {t u s g : Thread k} {i i' j j' m n p c h r t1 : Nat} {x x' xa : Item} {rc : Rec} {e e' i0 i1 a b f w : E} {y y' : Ev Loc} {en en' : Entry} {op op' : AsyncOp} {b1 b2 : Access Loc E .unit} {A B B' N : Nat} {fp : Fp}
include W

set_option quotPrecheck false in
local notation "Doo" => Do k q runs P ts F' H
set_option quotPrecheck false in
local notation "Tim" => Tim_ k q runs P ts F' H c
set_option quotPrecheck false in
local notation "Celt" => Cel k q runs P ts F' H c
set_option quotPrecheck false in
local notation "Hold" => CellHolds k q runs P ts F' H c
set_option quotPrecheck false in
local notation "Ld" => Loaded k q runs P ts F'
set_option quotPrecheck false in
local notation "St" => Stored k q runs P ts F'
set_option quotPrecheck false in
local notation "G_" j => 1000 * ((world runs c).K k q c t1 + t1 + j + 10)

omit W in
theorem holds_small {v : Nat} (h : Hold r p B v) : v < 2 ^ 32 := by
  obtain ⟨_, _, -, -, -, -, -, -, ⟨_, _, -, -, rfl⟩, -⟩ := h; exact Nat.mod_lt _ (by decide)

variable (hP : ∀ t, P t = runs t) (hX : (k.prog d).Executes runs H)
include hP hX
variable (ht : t1 < (world runs c).T) (hh : h < 2)
include ht

/-- The sums that a lane stores again. -/
theorem again_holds {o v : Nat} (hc : g.1.val = c) (hw : 8 ≤ wp g ∧ wp g < 12) (hh : h < 2) (hn : n < 8) (h' : St g (t1 + 1, j, 50 * h + 6 + 2 * n) o v) :
    o < 16 ∧ 1 ≤ j ∧ j < (world runs c).n k q c t1 ∧ Hold (32 * (wp g % 4) + ln g) (256 + 128 * h + 16 * n + o) ((G_ j) + (300 + (50 * h + 6 + 2 * n)) + 1) v ∧ (∃ p, (⟨t1 + 1, j, 50 * h + 3, .vote p true⟩ : Entry) ∈ prog k q g.1 (wld runs g) (wp g) (ln g)) := by
  obtain ⟨x, i, i0, s0, a, m, w, N, D, hpl, hx, ho, hw', rfl⟩ := W.st_ev hX h'
  have hU := W.world_at (by rw [hx]; rfl) D
  have hmem := W.ent D.seen.choose_spec.came
  have hT := W.st_holds hP hX (o := o) D hc hw' (A := (G_ j) + (300 + (50 * h + 6 + 2 * n))) (by rw [hpl, tau_11 hw ht])
  generalize hxe : x.toEntry = xe at hU hmem
  have hpl' : xe.place = _ := hxe ▸ hpl
  have hx' : xe.act = _ := hxe ▸ hx
  cases hU <;> simp only [Entry.place, Prod.mk.injEq, Act.tcst.injEq, reduceCtorEq] at hpl' hx' <;> first | (cases hx'; done) | omega | skip
  rename_i t2 j2 u2 i2 p1 p2 p3 g1 g2 g3 g4 g5 g6 g7
  obtain ⟨-, rfl, rfl⟩ := hx'
  obtain ⟨e1, rfl, e3⟩ := hpl'
  obtain rfl : t2 = t1 := by omega
  obtain rfl : u2 = h := by omega
  obtain rfl : i2 = n := by omega
  have hv := hot_vote hw hmem rfl (by exact g4)
  dsimp only at hv
  rw [show 50 * ((50 * u2 + 5 + 2 * i2 + 1) / 50) + 3 = 50 * u2 + 3 by omega] at hv
  subst hc
  exact ⟨ho, g3, g4, hT, hv⟩

/-- What a lane loads of the scores. -/
theorem score_gets {o v0 : Nat} {v : Val} (hc : s.1.val = c) (hw : wp s < 8) (hj : j < (world runs c).n k q c t1) (hn : n < 4) (h' : Ld s (t1 + 1, j, 3 + n) o v) (hv : Hold (32 * (wp s % 4) + ln s) (128 * (wp s / 4) + 32 * n + o) ((G_ j) + (200 + (3 + n))) v0) : v = .num v0 := by
  obtain ⟨x, i, i0, s0, a, m, w, D, hpl, hx, ho, hw'⟩ := W.ld_ev hX h'
  have hU := W.world_at (by rw [hx]; rfl) D
  have hT := (W.ld_gets hP hX (o := v0) (r := 32 * (wp s % 4) + ln s) (p := a + o) D hc hw' (A := (G_ j) + (200 + (3 + n))) (by rw [hpl, tau_8 hw ht, ite_eq_left (by omega)]))
  generalize hxe : x.toEntry = xe at hU
  have hpl' : xe.place = _ := hxe ▸ hpl
  have hx' : xe.act = _ := hxe ▸ hx
  cases hU <;> simp only [Entry.place, Prod.mk.injEq, Act.tcld.injEq, reduceCtorEq] at hpl' hx' <;> first | (cases hx'; done) | omega | skip
  rename_i i2 p1 g1 g2 g3 g4
  obtain ⟨-, rfl, rfl⟩ := hx'
  obtain rfl : i2 = n := by omega
  exact (hT hv).1
/-- What a lane loads of the sums to scale them, -/
theorem again_gets {o v0 : Nat} {v : Val} (hc : g.1.val = c) (hw : 8 ≤ wp g ∧ wp g < 12) (hh : h < 2) (hj : j < (world runs c).n k q c t1) (hn : n < 8) (h' : Ld g (t1 + 1, j, 50 * h + 5 + 2 * n) o v) (hv : Hold (32 * (wp g % 4) + ln g) (256 + 128 * h + 16 * n + o) ((G_ j) + (300 + (50 * h + 5 + 2 * n))) v0) : v = .num v0 := by
  obtain ⟨x, i, i0, s0, a, m, w, D, hpl, hx, ho, hw'⟩ := W.ld_ev hX h'
  have hU := W.world_at (by rw [hx]; rfl) D
  have hT := (W.ld_gets hP hX (o := v0) (r := 32 * (wp g % 4) + ln g) (p := a + o) D hc hw' (A := (G_ j) + (300 + (50 * h + 5 + 2 * n))) (by rw [hpl, tau_11 hw ht]))
  generalize hxe : x.toEntry = xe at hU
  have hpl' : xe.place = _ := hxe ▸ hpl
  have hx' : xe.act = _ := hxe ▸ hx
  have hwc : world runs c = wld runs g := by rw [← hc]
  cases hU <;> simp only [Entry.place, Prod.mk.injEq, Act.tcld.injEq, reduceCtorEq] at hpl' hx' <;> first | (cases hx'; done) | omega | skip
  · rename_i t2 j2 u2 i2 p1 p2 p3 g1 g2 g3 g4 g5 g6 g7
    obtain ⟨-, rfl, rfl⟩ := hx'
    obtain rfl : u2 = h := by omega
    obtain rfl : i2 = n := by omega
    exact (hT hv).1
  · exfalso
    rename_i t2 u2 i2 p1 g1 g2 g3 g4
    obtain ⟨e1, e2, e3⟩ := hpl'
    obtain rfl : t2 = t1 := by omega
    rw [hwc, ← hc] at hj; exact Nat.lt_irrefl _ (e2 ▸ hj)
/-- and at the end. -/
theorem out_gets {o v0 : Nat} {v : Val} (hc : g.1.val = c) (hw : 8 ≤ wp g ∧ wp g < 12) (hh : h < 2) (hj : j = (world runs c).n k q c t1) (hn : n < 8) (h' : Ld g (t1 + 1, j, 50 * h + 7 + 3 * n) o v) (hv : Hold (32 * (wp g % 4) + ln g) (256 + 128 * h + 16 * n + o) ((G_ j) + (300 + (50 * h + 7 + 3 * n))) v0) : v = .num v0 := by
  obtain ⟨x, i, i0, s0, a, m, w, D, hpl, hx, ho, hw'⟩ := W.ld_ev hX h'
  have hU := W.world_at (by rw [hx]; rfl) D
  have hT := (W.ld_gets hP hX (o := v0) (r := 32 * (wp g % 4) + ln g) (p := a + o) D hc hw' (A := (G_ j) + (300 + (50 * h + 7 + 3 * n))) (by rw [hpl, tau_11 hw ht]))
  generalize hxe : x.toEntry = xe at hU
  have hpl' : xe.place = _ := hxe ▸ hpl
  have hx' : xe.act = _ := hxe ▸ hx
  have hwc : world runs c = wld runs g := by rw [← hc]
  cases hU <;> simp only [Entry.place, Prod.mk.injEq, Act.tcld.injEq, reduceCtorEq] at hpl' hx' <;> first | (cases hx'; done) | omega | skip
  · exfalso
    rename_i t2 j2 u2 i2 p1 p2 p3 g1 g2 g3 g4 g5 g6 g7
    obtain ⟨e1, e2, e3⟩ := hpl'
    obtain rfl : t2 = t1 := by omega
    rw [hwc, ← hc] at hj; omega
  · rename_i t2 u2 i2 p1 g1 g2 g3 g4
    obtain ⟨-, rfl, rfl⟩ := hx'
    obtain rfl : u2 = h := by omega
    obtain rfl : i2 = n := by omega
    exact (hT hv).1

omit hP hX ht W in
theorem cel_in (hC : Celt r p w) (hu : IsUnit H w) (hr : r < 128) : H.In w (.cell c r p) := by
  obtain ⟨i9, b9, h9⟩ := hu
  have pl {i0 : E} {b1 : Access Loc E .unit} {a : Nat} (he : H.ev w = .unit i0 b1) (hf : b1.fp = plate c a) (h : a ≤ p ∧ p < a + 128) : H.In w (.cell c r p) := by
    simp only [Exec.In, Exec.fp, he, hf]; exact in_plate.2 ⟨r, hr, p - a, by omega, by congr 1; omega⟩
  cases hC with
  | grant D => rw [D.ev] at h9; cases h9
  | free D => rw [D.ev] at h9; cases h9
  | score D he _ _ _ _ _ _ _ _ hf hp => exact pl he hf hp
  | @prob _ _ _ _ _ _ _ u n _ _ _ D he _ _ _ _ _ _ _ _ _ hf hp => simp only [Exec.In, Exec.fp, he, hf]; exact mem_prob.2 ⟨r, hr, p - (64 + 128 * u + 8 * n), by omega, by congr 1; omega⟩
  | sum D he _ _ _ _ _ _ _ _ _ hf hp => exact pl he hf hp
  | ld D he => simp [Exec.In, Exec.fp, he]
  | st D he => simp [Exec.In, Exec.fp, he]
  | again D he _ _ _ _ _ _ _ _ _ _ hf => simp [Exec.In, Exec.fp, he, hf]
  | out D he => simp [Exec.In, Exec.fp, he]

/-- Whether they are stored again or not, the sums are there for the next block. -/
theorem next_ex {v : Nat} (hr : r < 128) (hh : h < 2) (h1 : 1 ≤ j) (hj : j < (world runs c).n k q c t1) (hm : m < 128) (hv : Hold r (256 + 128 * h + m) ((G_ j) + (100 + (mAt k q c (world runs c) t1 j h + 15)) + 1) v) :
    ∃ v', Hold r (256 + 128 * h + m) ((G_ (j + 1)) + (100 + (mAt k q c (world runs c) t1 (j + 1) h + 6))) v' := by
  by_cases hw : ∃ w, Celt r (256 + 128 * h + m) w ∧ IsUnit H w ∧ H.Writes w ∧ Tim w ((G_ j) + (300 + (50 * h + 6 + 2 * (m / 16))))
  · obtain ⟨w, w1, w2, w3, w4⟩ := hw
    obtain ⟨N, hN⟩ := (W.cel_data hP w1 w2).2.1 w3
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 (cel_in w1 w2 hr)
    exact ⟨_, W.still_again hP ht hh h1 hj (n := m / 16) (by omega) (by omega) (W.holds_of hP w2 w3 w4 ⟨N, i, hN, hi, rfl⟩)⟩
  · refine ⟨v, W.still_next hP ht hh h1 hj (by omega) (fun w w1 w2 w3 w4 => hw ⟨w, w1, w2, w3, ?_⟩) hv⟩
    rwa [show (256 + 128 * h + m - (256 + 128 * h)) / 16 = m / 16 by omega] at w4

/-- Every row's lane stores its probabilities. -/
theorem prob_ex (hD : Done k d runs F' z) (hc : t.1.val = c) (hne : runs t ≠ []) (hh : h < 2) (hj : j < (world runs c).n k q c t1) (hr : r < 128) (hn : n < 64) : ∃ v, Hold r (128 * h + 64 + n) ((G_ j) + (500 + if n / 16 < 3 then 9 + n / 16 else 15) + 1) v := by
  obtain ⟨s, hs, hw, hl⟩ := thread_at W.set t (w := 4 * h + r / 32) (l := r % 32) (by omega) (Nat.mod_lt _ (by decide))
  have hsc : s.1.val = c := (congrArg Fin.val hs).trans hc
  have hF := (hD.over s (hD.all t s hs.symm hne)).1
  obtain ⟨p, hm⟩ := all_store (k := k) (q := q) (c := c) (Wo := world runs c) (w := wp s) (l := ln s) (i := n / 16) (by omega) ht hj (by omega)
  subst hsc
  obtain ⟨i, m, rc, hS⟩ := W.seen_all hF hm
  have hd := hS.is
  unfold Is at hd
  obtain ⟨N, fp, hu⟩ : ∃ N fp, (rc.unit[0]?).bind (·[n % 16]?) = some (⟨fp, .write .weak (N : Nat)⟩ : Access Loc Nat .unit) := by
    cases hd with
    | @tcst _ _ _ _ vs hv =>
      have h1 : n % 16 < vs.length := by omega
      have h2 : n % 16 < (rowCells s.1 (wp s) (ln s) (128 * (wp s / 4) + 64 + 16 * (n / 16)) 16).length := by simp [rowCells]; omega
      exact ⟨vs[n % 16], _, by simp [List.getElem?_eq_getElem, h1, h2]; rfl⟩
  have := (W.prob_holds hP hX ht rfl (by omega) hj (by omega) (n := n / 16) ⟨_, i, rc, fp, p, _, _, N, hS, rfl, rfl, hu, rfl⟩).2
  rw [show 32 * (wp s % 4) + ln s = r by omega, show 128 * (wp s / 4) + 64 + 16 * (n / 16) + n % 16 = 128 * h + 64 + n by omega] at this
  exact ⟨_, this⟩

omit hP hX ht in
/-- A lane that does not vote for the scaling has no such store. -/
theorem no_again (hc : g.1.val = c) (hw : 8 ≤ wp g ∧ wp g < 12) (hr : r = 32 * (wp g % 4) + ln g) (hh : h < 2) (hj : j < (world runs c).n k q c t1) (hm : m < 128) (hv : ∃ p, (⟨t1 + 1, j, 50 * h + 3, .vote p false⟩ : Entry) ∈ prog k q g.1 (wld runs g) (wp g) (ln g))
    (hC : Celt r (256 + 128 * h + m) w) (hu : IsUnit H w) (hwr : H.Writes w) : ¬Tim w ((G_ j) + (300 + (50 * h + 6 + 2 * (m / 16)))) := by
  intro hN
  obtain ⟨t2, j2, n2, h2, g1, g2, g3, g4, g5⟩ := W.wr_at hC hu hwr hN
  have gK := K_all (k := k) (q := q) (world runs c) c t1 t2
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8⟩ := at_bounds (k := k) (q := q) (runs := runs) (c := c) (t1 := t2) g3 j2 n2
  rcases g5 with ⟨g5, g6, g7, e⟩ | ⟨g5, g6, g7, g8, e⟩ | ⟨g5, g6, g7, e⟩ | ⟨g5, g6, g7, g8, e, t', g9, g10, g11, s, g12⟩
  · omega
  · omega
  · generalize (if n2 < 6 then 6 + n2 else 8 + n2) = q9 at *; omega
  · obtain rfl : t' = g := W.lane_ext hc g9 hr g11 (by omega)
    obtain rfl : h2 = h := by omega
    obtain rfl : t2 = t1 := by
      rcases Nat.lt_trichotomy t1 t2 with h | h | h
      · have := gK.1 h; omega
      · exact h.symm
      · have := gK.2.1 h; omega
    obtain rfl : j2 = j := by omega
    obtain ⟨p, hv⟩ := hv
    obtain ⟨p', hp'⟩ := hot_vote hw g12 rfl hj
    dsimp only at hp'
    rw [show 50 * ((50 * h2 + 6 + 2 * n2) / 50) + 3 = 50 * h2 + 3 by omega] at hp'
    subst hc
    have := congrArg Entry.act (place_one (W.wp_lt t') hv hp' rfl)
    cases this
end Play

theorem Eight.alike {a a' b b' : Nat → Nat} {c c' w : Nat} (h : Eight a b c w) (ha : ∀ m < 128, a m = a' m) (hb : ∀ m < 128, b m = b' m) (hc : c = c') : Eight a' b' c' w := by
  subst hc
  obtain ⟨r, h0, h8, hs⟩ := h
  refine ⟨r, h0, h8, fun i hi v hv => hs i hi v ?_⟩
  rw [← hv]
  congr 1
  · refine Subtype.ext ?_
    change List.map _ _ = List.map _ _
    exact List.map_congr_left fun e he => ha _ (by have := List.mem_range.1 he; omega)
  · refine Subtype.ext ?_
    change List.map _ _ = List.map _ _
    exact List.map_congr_left fun e he => hb _ (by have := List.mem_range.1 he; omega)

variable {P Q : Thread k → List Rec} {ts : Thread k → List (Option Item)} {F' : Thread k → List Item} {z : Thread k → State} {t s g : Thread k} {t0 us r L : Nat}

/-- **The numbers' way through Tensor Memory in a tile.** -/
theorem cells_flow (W : Play k d q pre runs H P Q ts F' z) (hX : (k.prog d).Executes runs H) (hP : ∀ t, P t = runs t) (hD : Done k d runs F' z) (ht0 : t0 < (wld runs t).T) (hne : runs t ≠ []) (hL : L = (wld runs t).block k t.1 t0) (hu : us < 2) (hr : r < 128)
    (hs : s.1 = t.1) (hsw : wp s = 4 * us + r / 32) (hsl : ln s = r % 32) (hg : g.1 = t.1) (hgw : wp g = 8 + r / 32) (hgl : ln g = r % 32) : ∃ X O, Cells_ k d q runs P ts F' s g L ((wld runs t).n k q t.1 t0) t0 us r X O := by
  classical
  subst hL
  obtain ⟨c, hc⟩ : ∃ c, c = t.1.val := ⟨_, rfl⟩
  have hwd : wld runs t = world runs c := by rw [hc]
  rw [hwd] at ht0 ⊢; rw [← hc]
  -- the lane that has the products made
  obtain ⟨l, hl1, hl2, hl3⟩ := thread_at W.set t (w := 12) (l := (world runs c).lead 12) (by decide) (W.lead_lt c 12)
  have hlc : l.1.val = c := (congrArg Fin.val hl1).trans hc.symm
  have hl : Lead runs l := ⟨hl2, by rw [hl3, hl2, Play.wld_eq hl1, hwd]⟩
  have hlF := (hD.over l (hD.all t l hl1.symm hne)).1
  have hsc : s.1.val = c := (congrArg Fin.val hs).trans hc.symm
  have hgc : g.1.val = c := (congrArg Fin.val hg).trans hc.symm
  have er : 32 * (wp s % 4) + ln s = r := by omega
  have er' : 32 * (wp g % 4) + ln g = r := by omega
  have eu : wp s / 4 = us := by omega
  have hn : (world runs c).n k q c t0 = (world runs c).n k q c t0 := rfl
  generalize hnn : (world runs c).n k q c t0 = n at hn ⊢
  have h1n : 1 ≤ n := hnn ▸ n_pos t0
  -- the scores
  have hX0 (j : Nat) : ∃ X : Nat → Nat → Nat, j < n → (∀ r < 128, ∀ m < 128, CellHolds k q runs P ts F' H c r (128 * us + m) (1000 * ((world runs c).K k q c t0 + t0 + j + 10) + (100 + (sAt j us + 7)) + 1) (X r m)) ∧ ∀ r < 128, ∀ m < 128, let L := (world runs c).block k c t0
      Eight (fun f => cell k d q .q ((q.row0 L + 128 * us + r : Nat) : Int) f (q.tileH L) (q.tileB L)) (fun f => cell k d q .k (q.key0 L j + ((m : Nat) : Int)) f (q.tileH L) (q.tileB L)) 0 (X r m) := by
    by_cases hj : j < n
    · obtain ⟨X, h⟩ := W.score_all hP hX hl hlc hlF ht0 hu (j := j) (hnn ▸ hj)
      exact ⟨X, fun _ => h⟩
    · exact ⟨fun _ _ => 0, fun h => (hj h).elim⟩
  choose X0 hX0 using hX0
  -- the weights
  have hPr (j r e : Nat) : ∃ v, j < n → r < 128 → e < 64 → CellHolds k q runs P ts F' H c r (128 * us + 64 + e) (1000 * ((world runs c).K k q c t0 + t0 + j + 10) + (500 + if e / 16 < 3 then 9 + e / 16 else 15) + 1) v := by
    by_cases h : j < n ∧ r < 128 ∧ e < 64
    · obtain ⟨v, hv⟩ := W.prob_ex hP hX ht0 hD hc.symm hne hu (hnn ▸ h.1) h.2.1 h.2.2
      exact ⟨v, fun _ _ _ => hv⟩
    · exact ⟨0, fun h1 h2 h3 => (h ⟨h1, h2, h3⟩).elim⟩
  choose Pr hPr using hPr
  -- the sums
  obtain ⟨f, hf⟩ := chain (n := n) (S := fun j O => ∀ r < 128, ∀ m < 128, CellHolds k q runs P ts F' H c r (256 + 128 * us + m) (1000 * ((world runs c).K k q c t0 + t0 + (j + 1) + 10) + (100 + (mAt k q c (world runs c) t0 (j + 1) us + 15)) + 1) (O r m))
    (R := fun j _ O => ∃ C : Nat → Nat → Nat, (j ≠ 0 → ∀ r < 128, ∀ m < 128, CellHolds k q runs P ts F' H c r (256 + 128 * us + m) (1000 * ((world runs c).K k q c t0 + t0 + (j + 1) + 10) + (100 + (mAt k q c (world runs c) t0 (j + 1) us + 6))) (C r m)) ∧
      ∀ r < 128, ∀ m < 128, let L := (world runs c).block k c t0
        Eight (fun f => bits (Pr j r (f / 2)) (16 * (f % 2)) 16) (fun f => cell k d q .v (q.key0 L j + ((f : Nat) : Int)) m (q.tileH L) (q.tileB L)) (if j = 0 then 0 else C r m) (O r m)) (fun _ _ => 0) fun j hj O' hO' => by
    have hC (r m : Nat) : ∃ v, j ≠ 0 → r < 128 → m < 128 → CellHolds k q runs P ts F' H c r (256 + 128 * us + m) (1000 * ((world runs c).K k q c t0 + t0 + (j + 1) + 10) + (100 + (mAt k q c (world runs c) t0 (j + 1) us + 6))) v := by
      by_cases h : j ≠ 0 ∧ r < 128 ∧ m < 128
      · rw [ite_eq_right h.1] at hO'
        have := hO' r h.2.1 m h.2.2
        rw [show j - 1 + 1 = j by omega] at this
        obtain ⟨v, hv⟩ := W.next_ex hP hX ht0 h.2.1 hu (by omega) (hnn ▸ hj) h.2.2 this
        exact ⟨v, fun _ _ _ => hv⟩
      · exact ⟨0, fun h1 h2 h3 => (h ⟨h1, h2, h3⟩).elim⟩
    choose C hC using hC
    obtain ⟨O, h1, h2⟩ := W.sum_all hP hX hl hlc hlF ht0 hu (hnn ▸ hj) (Pr j) C (fun r hr e he => hPr j r e hj hr he) fun h0 r hr m hm => hC r m h0 hr hm
    exact ⟨O, h1, C, fun h0 r hr m hm => hC r m h0 hr hm, h2⟩
  -- what was there after the block before
  have hpre (j : Nat) (h1 : 1 ≤ j) (hj : j ≤ n) (m : Nat) (hm : m < 128) : CellHolds k q runs P ts F' H c r (256 + 128 * us + m) (1000 * ((world runs c).K k q c t0 + t0 + j + 10) + (100 + (mAt k q c (world runs c) t0 j us + 15)) + 1) (f (j - 1) r m) := by
    have := (hf (j - 1) (by omega)).1 r hr m hm
    rwa [show j - 1 + 1 = j by omega] at this
  have hOut {j m : Nat} (hj : j < n) (hm : m < 128) : (if j < n ∧ m < 128 then f j r m else 0) = f j r m := ite_eq_left ⟨hj, hm⟩
  have hXut {j m : Nat} (hj : j < n) (hm : m < 128) : (if j < n ∧ m < 128 then X0 j r m else 0) = X0 j r m := ite_eq_left ⟨hj, hm⟩
  refine ⟨fun j m => if j < n ∧ m < 128 then X0 j r m else 0, fun j m => if j < n ∧ m < 128 then f j r m else 0, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j hj m hm
    rw [hXut hj hm]
    exact (hX0 j hj).2 r hr m hm
  · intro j m
    constructor <;> split
    · rename_i h; exact Play.holds_small ((hX0 j h.1).1 r hr m h.2)
    · decide
    · rename_i h; exact Play.holds_small ((hf j h.1).1 r hr m h.2)
    · decide
  · intro j hj i hi e he v hv
    rw [hXut hj (by omega)]
    have h := W.still_scores hP ht0 hu (hnn ▸ hj) (by omega) hi ((hX0 j hj).1 r hr (32 * i + e) (by omega))
    exact W.score_gets hP hX ht0 hsc (by omega) (hnn ▸ hj) hi hv (by rw [er, eu, Nat.add_assoc]; exact h)
  · intro D V hSD hSV j hj m hm
    obtain ⟨C, hC, hE⟩ := (hf j hj).2
    rw [hOut hj hm]
    refine (hE r hr m hm).alike (fun f' hf' => ?_) (fun _ _ => rfl) ?_
    · have h1 := hSD j hj (f' / 2 / 16) (by omega) (f' / 2 % 16) (by omega)
      rw [Nat.div_add_mod] at h1
      have h2 := (W.prob_holds hP hX ht0 hsc (by omega) (hnn ▸ hj) (by omega) h1).2
      rw [er, eu, Nat.add_assoc, Nat.div_add_mod] at h2
      rw [W.holds_one hP (hPr j r (f' / 2) hj hr (by omega)) h2]
    · by_cases h0 : j = 0
      · rw [ite_eq_left h0, ite_eq_left h0]
      rw [ite_eq_right h0, ite_eq_right h0]
      refine W.holds_one hP (hC h0 r hr m hm) ?_
      rcases hSV j (by omega) hj with h | ⟨h, h'⟩
      · have h1 := h (m / 16) (by omega) (m % 16) (by omega)
        rw [Nat.div_add_mod] at h1
        obtain ⟨-, -, -, h2, -⟩ := W.again_holds hP hX ht0 hgc (by omega) hu (by omega) h1
        rw [er', Nat.add_assoc (256 + 128 * us), Nat.div_add_mod] at h2
        exact W.still_again hP ht0 hu (by omega) (hnn ▸ hj) (n := m / 16) (by omega) (by omega) h2
      · rw [h' m hm]
        rw [hOut (by omega) hm]
        refine W.still_next hP ht0 hu (by omega) (hnn ▸ hj) (by omega) (fun w w1 w2 w3 => ?_) (hpre j (by omega) hj.le m hm)
        rw [show (256 + 128 * us + m - (256 + 128 * us)) / 16 = m / 16 by omega]
        exact W.no_again hgc (by omega) er'.symm hu (hnn ▸ hj) hm h w1 w2 w3
  · intro j h1 hj i hi e he v hv
    rw [hOut (by omega) (by omega)]
    have h := W.still_load hP ht0 hu h1 (hnn ▸ hj) hi (by omega) (hpre j h1 hj.le (16 * i + e) (by omega))
    exact W.again_gets hP hX ht0 hgc (by omega) hu (hnn ▸ hj) hi hv (by rw [er', Nat.add_assoc (256 + 128 * us)]; exact h)
  · intro i hi e he v hv
    rw [hOut (by omega) (by omega)]
    have h := W.still_out hP ht0 hu hnn.symm h1n hi (by omega) (hpre n h1n le_rfl (16 * i + e) (by omega))
    exact W.out_gets hP hX ht0 hgc (by omega) hu hnn.symm hi hv (by rw [er', Nat.add_assoc (256 + 128 * us)]; exact h)
end Lachesis.FA4Causal
